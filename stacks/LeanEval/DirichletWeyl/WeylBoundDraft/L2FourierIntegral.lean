module
public import Mathlib.Analysis.Fourier.LpSpace

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.L2FourierIntegral
open Complex MeasureTheory FourierTransform
open scoped FourierTransform SchwartzMap ContDiff

/-- The genuine L² transform has the expected bilinear Schwartz-test pairing. -/
lemma schwartz_pair (F : Lp ℂ 2 (volume : Measure ℝ)) (φ : SchwartzMap ℝ ℂ) :
    (∫ x : ℝ, φ x • (𝓕 F) x) = ∫ x : ℝ, (𝓕 φ) x • F x := by
  have h := congrArg (fun T : TemperedDistribution ℝ ℂ => T φ)
    (Lp.fourier_toTemperedDistribution_eq F)
  simpa only [TemperedDistribution.fourier_apply,Lp.toTemperedDistribution_apply] using h.symm

/-- Fubini pairing for the ordinary Fourier integral of a genuine L¹ function. -/
lemma integral_pair (f : ℝ → ℂ) (hf : Integrable f volume) (φ : SchwartzMap ℝ ℂ) :
    (∫ x : ℝ, (𝓕 φ) x • f x) = ∫ x : ℝ, φ x • (𝓕 f) x := by
  simpa using! (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner φ.integrable hf)

/-- Actual L² and absolutely convergent ordinary Fourier transforms agree a.e. on L¹ ∩ L². -/
theorem fourier_ae (F : Lp ℂ 2 (volume : Measure ℝ)) (hF : Integrable (F : ℝ → ℂ) volume) :
    ((𝓕 F : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume] 𝓕 (F : ℝ → ℂ) := by
  have hc : Continuous (𝓕 (F : ℝ → ℂ)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hF
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (𝓕 F)).locallyIntegrable (by norm_num)) hc.locallyIntegrable
  intro g hg hcs
  have hcC : HasCompactSupport (Complex.ofRealCLM ∘ g) :=
    hcs.comp_left (g := Complex.ofRealCLM) rfl
  have hgC : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let φ : SchwartzMap ℝ ℂ := hcC.toSchwartzMap hgC
  have h := (schwartz_pair F φ).trans (integral_pair (F : ℝ → ℂ) hF φ)
  have hp (x : ℝ) : φ x = (g x : ℂ) := rfl
  simpa only [hp,Complex.real_smul,smul_eq_mul] using h

end DirichletWeylBound.L2FourierIntegral
