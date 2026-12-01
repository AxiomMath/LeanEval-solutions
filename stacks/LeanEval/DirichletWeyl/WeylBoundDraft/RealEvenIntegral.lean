module
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.RealEvenIntegral
open MeasureTheory Set

/-- An integrable even real function has precisely twice its positive-halfline integral. -/
lemma integral_eq_two_Ioi {f : ℝ→ℝ} (hf : Integrable f) (he : ∀t : ℝ,f (-t)=f t) :
    (∫t : ℝ,f t)=2*∫t in Ioi (0:ℝ),f t := by
  have h := integral_comp_neg_Ioi 0 f
  simp only [neg_zero] at h
  rw [show (fun t => f (-t))=f from funext he] at h
  have ha := intervalIntegral.integral_Iic_add_Ioi (b:=0) hf.integrableOn hf.integrableOn
  rw [←h] at ha
  linear_combination -ha

end DirichletWeylBound.RealEvenIntegral
