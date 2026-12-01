module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SmoothCuspUnscale
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalCuspSmoothRepresentative

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalSmoothAutomorphy
open Complex MeasureTheory CompactQuotientL2 CuspidalZeroMode CuspBandRestriction
open EffectiveNebentypus AutomorphicLaplacian CuspNebentypus HyperbolicQuotient CompactQuotientGreen
open scoped ENNReal Topology ContDiff
variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q) (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : laplacian (character χ) (norm_character χ) u = (lam:ℂ) • u.val)
  (i : RationalCuspAtlas.Orbits q) (hs : Singular χ (RationalCuspAtlas.matrix i))

/-- The genuine global function obtained from the exact original Fourier–Bessel synthesis. -/
def function : UpperHalfPlane → ℂ :=
  SmoothCuspUnscale.unscale (CuspScaling.scaling q (RationalCuspAtlas.matrix i))
    (OriginalCuspBesselSmooth.function χ u lam he i hs)

/-- This global original representative is C∞ in the genuine upper-half-plane chart. -/
theorem contDiffOn_coord :
    ContDiffOn ℝ ∞ (coord (function χ u lam he i hs)) CompactPoincareSeries.upper := by
  apply SmoothCuspUnscale.contDiffOn_coord _ _ (OriginalCuspBesselSmooth.contDiffOn_function χ u lam he i hs)
  change 0 < ((CuspScaling.scaling q (RationalCuspAtlas.matrix i)).det : ℝ)
  rw [CuspScaling.scaling_det]
  norm_num

/-- The global function is everywhere continuous. -/
theorem continuous : Continuous (function χ u lam he i hs) :=
  continuous_of_coord (contDiffOn_coord χ u lam he i hs).continuousOn

/-- The derived global smooth function is equal to the original eigenvector representative AE. -/
theorem ae_eq (hc : u.val ∈ CuspidalZeroModeClosed.closedSubmodule χ) :
    representative χ u.val =ᵐ[volume] function χ u lam he i hs := by
  have ha := PlaneHyperbolicAE.of_plane (OriginalCuspSmoothRepresentative.ae_eq χ u lam he i hs hc)
  have ht := (measurePreserving_smul (CuspScaling.scaling q (RationalCuspAtlas.matrix i))⁻¹ volume).quasiMeasurePreserving.ae ha
  filter_upwards [ht] with z hz
  have hc (w : UpperHalfPlane) : (⟨w.re,w.im⟩ : ℂ) = (w:ℂ) := Complex.ext rfl rfl
  simpa only [pull,hc,UpperHalfPlane.ofComplex_apply,smul_inv_smul,function,SmoothCuspUnscale.unscale] using hz

/-- Exact character automorphy follows from genuine AE identification and continuity. -/
theorem automorphic (hc : u.val ∈ CuspidalZeroModeClosed.closedSubmodule χ)
    (g : effectiveGamma0 q) (z : UpperHalfPlane) :
    function χ u lam he i hs (g • z) = character χ g * function χ u lam he i hs z := by
  have h := ae_eq χ u lam he i hs hc
  have hg := (measurePreserving_smul g volume).quasiMeasurePreserving.ae h
  have ha : (fun z => function χ u lam he i hs (g • z)) =ᵐ[volume]
      (fun z => character χ g * function χ u lam he i hs z) := by
    filter_upwards [h,hg] with w hw hgw
    rw [← hgw,representative_automorphic,hw]
  have hgc : Continuous (fun w : UpperHalfPlane => g • w) := by
    obtain ⟨a,rfl⟩ := gamma0Projection_surjective q g
    exact continuous_const_smul (a.val : GL (Fin 2) ℝ)
  exact congrFun (PlaneHyperbolicAE.eq_of_ae ha
    ((continuous χ u lam he i hs).comp hgc)
    (continuous_const.mul (continuous χ u lam he i hs))) z

/-- Restricting the actual smooth function gives precisely the original quotient L² class. -/
theorem ae_domain (hc : u.val ∈ CuspidalZeroModeClosed.closedSubmodule χ) :
    function χ u lam he i hs =ᵐ[volume.restrict (gamma0Domain q)] u.val := by
  have h : function χ u lam he i hs =ᵐ[volume.restrict (gamma0Domain q)] representative χ u.val :=
    ae_restrict_of_ae (ae_eq χ u lam he i hs hc).symm
  exact h.trans (representative_ae_domain χ u.val)

/-- Actual square integrability of the constructed smooth representative. -/
theorem memLp (hc : u.val ∈ CuspidalZeroModeClosed.closedSubmodule χ) :
    MemLp (function χ u lam he i hs) 2 (volume.restrict (gamma0Domain q)) :=
  (memLp_congr_ae (ae_domain χ u lam he i hs hc)).mpr (Lp.memLp u.val)

/-- The actual Lp value of the smooth function is the unchanged original eigenvector. -/
theorem toLp_eq (hc : u.val ∈ CuspidalZeroModeClosed.closedSubmodule χ) :
    (memLp χ u lam he i hs hc).toLp (function χ u lam he i hs) = u.val := by
  apply Lp.ext
  exact (MemLp.coeFn_toLp _).trans (ae_domain χ u lam he i hs hc)

/-- All original singular cusp zero modes are retained. -/
theorem cuspidal (hc : u.val ∈ CuspidalZeroModeClosed.closedSubmodule χ) :
    AEZeroMode χ (function χ u lam he i hs) :=
  (aeZeroMode_congr χ (measurable_representative χ u.val)
    (continuous χ u lam he i hs).measurable (ae_eq χ u lam he i hs hc)).mp hc

end DirichletWeylBound.OriginalSmoothAutomorphy
