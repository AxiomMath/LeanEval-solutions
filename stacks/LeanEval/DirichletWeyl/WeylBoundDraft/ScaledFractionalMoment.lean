module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option maxSynthPendingDepth 3

@[expose] public section
namespace DirichletWeylBound.ScaledFractionalMoment

/-- Fractional powers between zero and two are controlled on both sides of the unit scale. -/
lemma rpow_le_one_add_sq {x s : ℝ} (hx : 0≤x) (hs : 0≤s) (hs2 : s≤2) :
    x^s≤1+x^2 := by
  by_cases h : x≤1
  · exact (Real.rpow_le_one hx h hs).trans (by nlinarith [sq_nonneg x])
  · have h := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) hs2
    rw [Real.rpow_two] at h
    exact h.trans (by linarith)

/-- Scaling before interpolation retains the fractional height power. -/
lemma scaled_bound {x T s : ℝ} (hx : 0≤x) (hT : 0<T) (hs : 0≤s) (hs2 : s≤2) :
    x^s≤T^s*(1+x^2/T^2) := by
  have h := mul_le_mul_of_nonneg_left
    (rpow_le_one_add_sq (div_nonneg hx hT.le) hs hs2) (Real.rpow_nonneg hT.le s)
  rw [Real.div_rpow hx hT.le,div_pow] at h
  have ht : T^s≠0 := (Real.rpow_pos_of_pos hT s).ne'
  simpa only [mul_div_cancel₀ _ ht] using h

end DirichletWeylBound.ScaledFractionalMoment
