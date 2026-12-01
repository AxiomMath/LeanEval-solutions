module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalHeckeCoefficients
public import LeanEval.DirichletWeyl.WeylBoundDraft.PlaneHyperbolicAE
public import LeanEval.DirichletWeyl.WeylBoundDraft.ReflectionFourierModes

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SmoothInfinityCoefficient
open MeasureTheory CuspidalZeroMode EffectiveNebentypus AutomorphicLaplacian

/-- The literal unit-interval Fourier coefficient of an actual upper-half-plane function. -/
def coefficient (F : UpperHalfPlane → ℂ) (n : ℤ) (y : ℝ) : ℂ :=
  UnitIntervalFourier.coeff (fun x => F (UpperHalfPlane.ofComplex (⟨x,y⟩:ℂ))) n

/-- Continuous original functions have continuous Fourier coefficients on positive heights. -/
lemma continuousOn (F : UpperHalfPlane → ℂ) (hF : Continuous F) (n : ℤ) :
    ContinuousOn (coefficient F n) (Set.Ioi (0:ℝ)) := by
  have hc : Continuous (fun p : Set.Ioi (0:ℝ) × ℝ =>
      CuspFourierPhase.phase (-n) p.2 * F ⟨(⟨p.2,p.1.val⟩:ℂ),p.1.property⟩) := by
    apply ((CuspFourierPhase.smooth (-n)).continuous.comp continuous_snd).mul
    apply hF.comp
    apply Continuous.upperHalfPlaneMk
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
  let : LocallyCompactSpace (Set.Ioi (0:ℝ)) := isOpen_Ioi.locallyCompactSpace
  have hi := continuous_parametric_integral_of_continuous (μ := volume)
    (f := fun (y : Set.Ioi (0:ℝ)) (x : ℝ) =>
      CuspFourierPhase.phase (-n) x * F ⟨(⟨x,y.val⟩:ℂ),y.property⟩)
    hc (s := Set.Icc (0:ℝ) 1) isCompact_Icc
  apply continuousOn_iff_continuous_domRestrict.mpr
  convert hi using 1
  funext y
  change coefficient F n y.val = _
  simp only [coefficient,UnitIntervalFourier.coeff,integral_Ico_eq_integral_Ioc,integral_Icc_eq_integral_Ioc]
  apply integral_congr_ae
  filter_upwards [] with x
  congr 2
  exact UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x,y.val⟩:ℂ)) y.property

variable {q : ℕ} [NeZero q]

/-- The actual smooth representative retains the literal original modes almost everywhere in height. -/
lemma ae_original (χ : DirichletCharacter ℂ q) (v : CompactQuotientL2.DomainL2 q)
    (F : UpperHalfPlane → ℂ) (hF : Continuous F) (he : representative χ v =ᵐ[volume] F) (n : ℤ) :
    CuspFourierMode.mode χ v 1 n =ᵐ[volume.restrict (Set.Ioi (0:ℝ))] coefficient F n := by
  filter_upwards [CuspSliceAE.slice_ae (q := q) (measurable_representative χ v) hF.measurable he 1] with y hy
  simp only [ReflectionFourierModes.mode_coeff,UnitIntervalFourier.coeff,coefficient]
  apply integral_congr_ae
  filter_upwards [hy] with x hx
  simp only [CuspTailEnergy.slice,OriginalInfinityZeroMode.scaling_one,one_smul] at hx ⊢
  rw [hx]

/-- Literal smooth Fourier coefficients equal the genuine K coefficients at EVERY positive height. -/
theorem equals_profile (χ : DirichletCharacter ℂ q)
    (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
    (he : laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)
    (F : UpperHalfPlane → ℂ) (hF : Continuous F) (hrep : representative χ u.val =ᵐ[volume] F)
    (n : ℤ) (hn : n≠0) {y : ℝ} (hy : 0<y) :
    coefficient F n y = OriginalHeckeCoefficients.coefficient χ u lam he n *
      OriginalPoincareBessel.profile (Complex.sqrt (1/4-(lam:ℂ))) n y := by
  exact Measure.eqOn_of_ae_eq
    ((ae_original χ u.val F hF hrep n).symm.trans (OriginalHeckeCoefficients.coefficient_spec χ u lam he n hn))
    (continuousOn F hF n) (continuousOn_const.mul (OriginalPoincareBessel.continuousOn_profile _ hn))
    (by simpa only [isOpen_Ioi.interior_eq] using (subset_closure : Set.Ioi (0:ℝ) ⊆ closure (Set.Ioi 0))) hy

/-- The actual smooth cuspidal representative has zero constant Fourier coefficient at every positive height. -/
theorem zero_mode (χ : DirichletCharacter ℂ q) (v : CompactQuotientL2.DomainL2 q)
    (hc : v ∈ CuspidalZeroModeClosed.closedSubmodule χ) (F : UpperHalfPlane → ℂ)
    (hF : Continuous F) (hrep : representative χ v =ᵐ[volume] F) {y : ℝ} (hy : 0<y) :
    coefficient F 0 y=0 := by
  exact Measure.eqOn_of_ae_eq
    ((ae_original χ v F hF hrep 0).symm.trans (OriginalInfinityZeroMode.mode_one_zero χ v hc))
    (continuousOn F hF 0) continuousOn_const
    (by simpa only [isOpen_Ioi.interior_eq] using (subset_closure : Set.Ioi (0:ℝ) ⊆ closure (Set.Ioi 0))) hy

end DirichletWeylBound.SmoothInfinityCoefficient
