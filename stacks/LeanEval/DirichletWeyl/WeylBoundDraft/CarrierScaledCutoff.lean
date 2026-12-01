module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierGaussianConsumer

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.CarrierScaledCutoff

lemma smooth {κ : ℝ → ℂ} (hκ : ContDiff ℝ ∞ κ) (R : ℝ) :
    ContDiff ℝ ∞ (fun v : ℝ => κ (v/R)) := hκ.comp (by fun_prop)

lemma support {κ : ℝ → ℂ} (hs : Function.support κ ⊆ Icc (-2:ℝ) 2)
    {R : ℝ} (hR : 0<R) (hRh : R≤1/2) :
    Function.support (fun v : ℝ => κ (v/R)) ⊆ Icc (-1:ℝ) 1 := by
  intro v hv
  have h := abs_le.mpr (hs hv)
  rw [abs_div,abs_of_pos hR] at h
  have ha := (div_le_iff₀ hR).mp h
  exact abs_le.mp (by linarith : |v|≤1)

lemma compact {κ : ℝ → ℂ} (hs : Function.support κ ⊆ Icc (-2:ℝ) 2)
    {R : ℝ} (hR : 0<R) (hRh : R≤1/2) :
    HasCompactSupport (fun v : ℝ => κ (v/R)) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc (support hs hR hRh)

/-- The true physical cutoff L1 mass rescales by exactly R. -/
lemma integral_norm (κ : ℝ → ℂ) {R : ℝ} (hR : 0<R) :
    (∫v : ℝ,‖κ (v/R)‖)=R*(∫v : ℝ,‖κ v‖) := by
  have h := Measure.integral_comp_mul_left (fun v : ℝ => ‖κ v‖) R⁻¹
  simpa only [inv_inv,abs_of_pos hR,smul_eq_mul,div_eq_mul_inv,mul_comm] using h

end DirichletWeylBound.CarrierScaledCutoff
