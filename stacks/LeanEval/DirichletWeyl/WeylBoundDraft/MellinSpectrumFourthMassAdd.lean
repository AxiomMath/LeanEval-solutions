module

public import LeanEval.DirichletWeyl.WeylBoundDraft.MellinSpectrumFourthMass

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.MellinSpectrumFourthMassAdd
open Complex Real MeasureTheory ProductMellin

/-- The same degree-four norm mass controls the sum of two genuine carrier spectra. -/
theorem integrable (σ : Fin 4 → ℝ) (R₁ R₂ : Space 4 → ℂ)
    (h₁ : AEStronglyMeasurable R₁) (h₂ : AEStronglyMeasurable R₂)
    (hi₁ : Integrable (fun t => (1+‖verticalLine σ t‖)^4*‖R₁ t‖))
    (hi₂ : Integrable (fun t => (1+‖verticalLine σ t‖)^4*‖R₂ t‖)) :
    Integrable (fun t => (1+‖verticalLine σ t‖)^4*‖R₁ t+R₂ t‖) := by
  have hvl : Continuous (verticalLine σ) := continuous_pi (fun i => continuous_const.add
    ((Complex.continuous_ofReal.comp (contDiff_coordinate i).continuous).mul continuous_const))
  have hw : Continuous (fun t : Space 4 => (1+‖verticalLine σ t‖)^4) :=
    (continuous_const.add hvl.norm).pow 4
  apply (hi₁.add hi₂).mono' (hw.aestronglyMeasurable.mul (h₁.add h₂).norm)
  filter_upwards [] with t
  dsimp only [Pi.mul_apply,Pi.add_apply]
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤(1+‖verticalLine σ t‖)^4*‖R₁ t+R₂ t‖)]
  simpa only [mul_add] using mul_le_mul_of_nonneg_left (norm_add_le (R₁ t) (R₂ t))
    (by positivity : 0≤(1+‖verticalLine σ t‖)^4)

lemma mass_le (σ : Fin 4 → ℝ) (R₁ R₂ : Space 4 → ℂ)
    (h₁ : AEStronglyMeasurable R₁) (h₂ : AEStronglyMeasurable R₂)
    (hi₁ : Integrable (fun t => (1+‖verticalLine σ t‖)^4*‖R₁ t‖))
    (hi₂ : Integrable (fun t => (1+‖verticalLine σ t‖)^4*‖R₂ t‖)) :
    (∫t : Space 4,(1+‖verticalLine σ t‖)^4*‖R₁ t+R₂ t‖)≤
      (∫t : Space 4,(1+‖verticalLine σ t‖)^4*‖R₁ t‖)+
      (∫t : Space 4,(1+‖verticalLine σ t‖)^4*‖R₂ t‖) := by
  rw [←integral_add hi₁ hi₂]
  apply integral_mono (integrable σ R₁ R₂ h₁ h₂ hi₁ hi₂) (hi₁.add hi₂)
  intro t
  dsimp only [Pi.add_apply]
  simpa only [mul_add] using mul_le_mul_of_nonneg_left (norm_add_le (R₁ t) (R₂ t))
    (by positivity : 0≤(1+‖verticalLine σ t‖)^4)

end DirichletWeylBound.MellinSpectrumFourthMassAdd
