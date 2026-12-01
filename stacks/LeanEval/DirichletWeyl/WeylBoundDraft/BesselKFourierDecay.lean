module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselK
public import Mathlib.Analysis.SpecialFunctions.Exp

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.BesselKFourierDecay

open MeasureTheory Complex BesselK

/-- Half the exponential decay remains after the uniform integrable majorant is taken. -/
theorem norm_integrand_exp_decay {a x R : ℝ} (ha : 0 < a) (hx : a ≤ x)
    {ν : ℂ} (hν : |ν.re| ≤ R) (u : ℝ) :
    ‖integrand ν x u‖ ≤ Real.exp (-x/2) * gaussian (a/2) R u := by
  have hhalf := norm_integrand_le (by positivity : 0 < a/2) (by linarith : a/2 ≤ x/2) hν u
  calc
    ‖integrand ν x u‖ ≤ Real.exp (-x/2) * ‖integrand ν (x/2) u‖ := by
      rw [norm_integrand,norm_integrand,← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hc : 1 ≤ Real.cosh u := Real.one_le_cosh u
      nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hhalf (Real.exp_pos _).le

/-- The actual Bessel K integral decays exponentially, uniformly on right half-rays. -/
theorem norm_K_exp_decay {a : ℝ} (ha : 0 < a) (R : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, a ≤ x → ∀ ν : ℂ, |ν.re| ≤ R →
      ‖K ν x‖ ≤ B * Real.exp (-x/2) := by
  refine ⟨(1/2)*(∫ u : ℝ, gaussian (a/2) R u),?_,?_⟩
  · apply mul_nonneg (by norm_num)
    exact integral_nonneg (fun u => by unfold gaussian; positivity)
  intro x hx ν hν
  have hi := (integrable_gaussian (by positivity : 0 < a/2) R).const_mul (Real.exp (-x/2))
  have hb := integral_mono_ae (integrable_integrand ν (by linarith : 0 < x)).norm hi
    (Filter.Eventually.of_forall (norm_integrand_exp_decay ha hx hν))
  rw [integral_const_mul] at hb
  rw [K,norm_mul]
  simp only [norm_div,norm_one,Complex.norm_ofNat]
  calc
    (1/2)*‖∫ u : ℝ, integrand ν x u‖ ≤ (1/2)*(∫ u : ℝ, ‖integrand ν x u‖) :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by norm_num)
    _ ≤ (1/2)*(Real.exp (-x/2)*(∫ u : ℝ, gaussian (a/2) R u)) :=
      mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = _ := by ring

/-- Every polynomial times a decaying exponential is summable over signed integers. -/
theorem summable_int_pow_mul_exp (k : ℕ) {b : ℝ} (hb : 0 < b) :
    Summable (fun n : ℤ => |(n : ℝ)|^k * Real.exp (-b*|(n : ℝ)|)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa using Real.summable_pow_mul_exp_neg_nat_mul k hb

end DirichletWeylBound.BesselKFourierDecay
