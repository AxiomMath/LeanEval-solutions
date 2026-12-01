module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.CompactFourierPairing
open Complex Real MeasureTheory Set
open scoped FourierTransform ComplexConjugate ContDiff

@[expose] def schwartz (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) {a b : ℝ}
    (hs : Function.support g ⊆ Icc a b) : SchwartzMap ℝ ℂ :=
  (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs).toSchwartzMap hg

lemma coe_schwartz (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) {a b : ℝ}
    (hs : Function.support g ⊆ Icc a b) : (schwartz g hg hs : ℝ → ℂ) = g := rfl

lemma fourier_memLp (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) {a b : ℝ}
    (hs : Function.support g ⊆ Icc a b) : MemLp (𝓕 g) 2 (volume : Measure ℝ) := by
  simpa only [SchwartzMap.fourier_coe, coe_schwartz] using (𝓕 (schwartz g hg hs)).memLp 2 volume

lemma integrable_pair (g h : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    {a b c d : ℝ} (hgs : Function.support g ⊆ Icc a b) (hhs : Function.support h ⊆ Icc c d) :
    Integrable (fun ξ : ℝ => 𝓕 g ξ * conj (𝓕 h ξ)) :=
  (fourier_memLp g hg hgs).integrable_mul (fourier_memLp h hh hhs).star

lemma integrable_reflected_pair (g h : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    {a b c d : ℝ} (hgs : Function.support g ⊆ Icc a b) (hhs : Function.support h ⊆ Icc c d) :
    Integrable (fun ξ : ℝ => 𝓕 g ξ * conj (𝓕 h (-ξ))) :=
  (fourier_memLp g hg hgs).integrable_mul
    ((fourier_memLp h hh hhs).comp_measurePreserving (volume : Measure ℝ).measurePreserving_neg).star

lemma integral_pair (g h : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    {a b c d : ℝ} (hgs : Function.support g ⊆ Icc a b) (hhs : Function.support h ⊆ Icc c d) :
    (∫ ξ : ℝ, 𝓕 g ξ * conj (𝓕 h ξ)) = ∫ x : ℝ, g x * conj (h x) := by
  simpa only [RCLike.inner_apply, SchwartzMap.fourier_coe, coe_schwartz, mul_comm] using
    SchwartzMap.integral_inner_fourier_fourier (schwartz h hh hhs) (schwartz g hg hgs)

lemma integral_norm_sq (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) {a b : ℝ}
    (hs : Function.support g ⊆ Icc a b) :
    (∫ ξ : ℝ, ‖𝓕 g ξ‖ ^ 2) = ∫ x : ℝ, ‖g x‖ ^ 2 := by
  simpa only [SchwartzMap.fourier_coe, coe_schwartz] using SchwartzMap.integral_norm_sq_fourier (schwartz g hg hs)

lemma integrable_norm_sq (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) {a b : ℝ}
    (hs : Function.support g ⊆ Icc a b) : Integrable (fun ξ : ℝ => ‖𝓕 g ξ‖ ^ 2) :=
  (memLp_two_iff_integrable_sq_norm (fourier_memLp g hg hs).aestronglyMeasurable).mp (fourier_memLp g hg hs)

lemma self_pair (g : ℝ → ℂ) :
    (∫ x : ℝ, g x * conj (g x)) = (((∫ x : ℝ, ‖g x‖ ^ 2) : ℝ) : ℂ) := by
  calc
    _ = ∫ x : ℝ, ((‖g x‖ ^ 2 : ℝ) : ℂ) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x => by
        dsimp only
        rw [← RCLike.inner_apply, inner_self_eq_norm_sq_to_K]
        simp only [Complex.ofReal_pow]
        rfl)
    _ = _ := integral_complex_ofReal

lemma norm_toLp_sq (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) {a b : ℝ}
    (hs : Function.support g ⊆ Icc a b) :
    ‖(schwartz g hg hs).toLp 2 volume‖ ^ 2 = ∫ x : ℝ, ‖g x‖ ^ 2 := by
  have h := SchwartzMap.inner_toL2_toL2_eq (schwartz g hg hs) (schwartz g hg hs) volume
  simp_rw [inner_self_eq_norm_sq_to_K] at h
  change ((‖(schwartz g hg hs).toLp 2 volume‖ : ℂ) ^ 2) =
    ∫ x : ℝ, (‖g x‖ : ℂ) ^ 2 at h
  simp_rw [← Complex.ofReal_pow] at h
  rw [integral_complex_ofReal] at h
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_pow, coe_schwartz] using h

end DirichletWeylBound.CompactFourierPairing
