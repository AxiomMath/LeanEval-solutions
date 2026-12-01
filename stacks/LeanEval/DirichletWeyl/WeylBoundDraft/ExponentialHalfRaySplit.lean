module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Positivity.Finset

set_option maxSynthPendingDepth 3

@[expose] public section
namespace DirichletWeylBound.ExponentialHalfRaySplit

/-- A linear height loss leaves independent frequency and height exponential savings. -/
lemma linear_split {b N y : ℝ} (hb : 0 < b) (hN : 1 ≤ N) (hy : 1 ≤ y) :
    y*Real.exp (-b*N*y) ≤ (4/b)*Real.exp (-(b/2)*N)*Real.exp (-(b/4)*y) := by
  have hN0 : 0 ≤ N := le_trans zero_le_one hN
  have hy0 : 0 ≤ y := le_trans zero_le_one hy
  have hNy1 := mul_le_mul_of_nonneg_left hy hN0
  have hNy2 := mul_le_mul_of_nonneg_right hN hy0
  have he : Real.exp (-b*N*y) ≤ Real.exp (-(b/2)*N)*Real.exp (-(b/2)*y) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left hNy1 hb.le,
      mul_le_mul_of_nonneg_left hNy2 hb.le]
  have hlin : y ≤ (4/b)*Real.exp ((b/4)*y) := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hb).mpr
    nlinarith only [Real.add_one_le_exp ((b/4)*y)]
  calc
    _ ≤ ((4/b)*Real.exp ((b/4)*y))*(Real.exp (-(b/2)*N)*Real.exp (-(b/2)*y)) :=
      mul_le_mul hlin he (Real.exp_pos _).le (by positivity)
    _ = (4/b)*Real.exp (-(b/2)*N)*(Real.exp ((b/4)*y)*Real.exp (-(b/2)*y)) := by ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

end DirichletWeylBound.ExponentialHalfRaySplit
