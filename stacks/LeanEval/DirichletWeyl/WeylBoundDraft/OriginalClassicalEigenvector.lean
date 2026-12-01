module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalSmoothAutomorphy
public import LeanEval.DirichletWeyl.WeylBoundDraft.FourierBesselClassicalPDE

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalClassicalEigenvector
open Complex MeasureTheory CompactQuotientL2 CuspidalZeroMode
open EffectiveNebentypus AutomorphicLaplacian CuspNebentypus HyperbolicQuotient CompactQuotientGreen
open scoped ENNReal Topology ContDiff
variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q) (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : laplacian (character χ) (norm_character χ) u = (lam:ℂ) • u.val)
  (i : RationalCuspAtlas.Orbits q) (hs : Singular χ (RationalCuspAtlas.matrix i))

/-- The constructed global smooth original eigenvector satisfies the classical Δ equation everywhere. -/
theorem Delta_function (z : UpperHalfPlane) :
    Delta (OriginalSmoothAutomorphy.function χ u lam he i hs) z =
      (lam:ℂ) * OriginalSmoothAutomorphy.function χ u lam he i hs z := by
  have hg : 0 < (CuspScaling.scaling q (RationalCuspAtlas.matrix i)).val.det := by
    change 0 < ((CuspScaling.scaling q (RationalCuspAtlas.matrix i)).det : ℝ)
    rw [CuspScaling.scaling_det]
    norm_num
  exact (SmoothCuspUnscale.Delta_unscale _ hg
    (OriginalCuspBesselSmooth.contDiffOn_function χ u lam he i hs) z).trans
    (FourierBesselClassicalPDE.original χ u lam he i hs _
      ((CuspScaling.scaling q (RationalCuspAtlas.matrix i))⁻¹ • z).im_pos)

/-- Choosing another singular cusp produces the same genuine global smooth function. -/
theorem independent (hc : u.val ∈ CuspidalZeroModeClosed.closedSubmodule χ)
    (j : RationalCuspAtlas.Orbits q) (hj : Singular χ (RationalCuspAtlas.matrix j)) :
    OriginalSmoothAutomorphy.function χ u lam he i hs =
      OriginalSmoothAutomorphy.function χ u lam he j hj :=
  PlaneHyperbolicAE.eq_of_ae
    ((OriginalSmoothAutomorphy.ae_eq χ u lam he i hs hc).symm.trans
      (OriginalSmoothAutomorphy.ae_eq χ u lam he j hj hc))
    (OriginalSmoothAutomorphy.continuous χ u lam he i hs)
    (OriginalSmoothAutomorphy.continuous χ u lam he j hj)

/-- The single global function has the exact original K synthesis in every singular cusp. -/
theorem scaled_eq (hc : u.val ∈ CuspidalZeroModeClosed.closedSubmodule χ)
    (j : RationalCuspAtlas.Orbits q) (hj : Singular χ (RationalCuspAtlas.matrix j))
    (z : UpperHalfPlane) :
    OriginalSmoothAutomorphy.function χ u lam he i hs
      (CuspScaling.scaling q (RationalCuspAtlas.matrix j) • z) =
    OriginalCuspBesselSmooth.function χ u lam he j hj (z.re,z.im) := by
  rw [independent χ u lam he i hs hc j hj]
  exact SmoothCuspUnscale.unscale_smul _ _ z

include he i hs in
/-- A genuine smooth automorphic classical eigenfunction in the unchanged original quotient L² class,
with all original cuspidal zero modes, produced from the weak eigenvector and no regularity premise. -/
theorem exists_representative (hc : u.val ∈ CuspidalZeroModeClosed.closedSubmodule χ) :
    ∃ F : UpperHalfPlane → ℂ,
      ContDiffOn ℝ ∞ (coord F) CompactPoincareSeries.upper ∧
      (∀ g : effectiveGamma0 q, ∀ z, F (g • z) = character χ g * F z) ∧
      (∀ z, Delta F z = (lam:ℂ) * F z) ∧
      (representative χ u.val =ᵐ[volume] F) ∧
      AEZeroMode χ F ∧
      ∃ hF : MemLp F 2 (volume.restrict (gamma0Domain q)), hF.toLp F = u.val :=
  ⟨OriginalSmoothAutomorphy.function χ u lam he i hs,
    OriginalSmoothAutomorphy.contDiffOn_coord χ u lam he i hs,
    OriginalSmoothAutomorphy.automorphic χ u lam he i hs hc,
    Delta_function χ u lam he i hs,
    OriginalSmoothAutomorphy.ae_eq χ u lam he i hs hc,
    OriginalSmoothAutomorphy.cuspidal χ u lam he i hs hc,
    OriginalSmoothAutomorphy.memLp χ u lam he i hs hc,
    OriginalSmoothAutomorphy.toLp_eq χ u lam he i hs hc⟩

end DirichletWeylBound.OriginalClassicalEigenvector
