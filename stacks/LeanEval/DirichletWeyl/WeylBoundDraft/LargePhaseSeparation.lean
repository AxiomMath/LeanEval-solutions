module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.Ring.RingNF

set_option maxSynthPendingDepth 3

@[expose] public section
namespace DirichletWeylBound.LargePhaseSeparation

/-- Separating phase from the square of the genuine profile height absorbs the variable jet cost. -/
lemma height_power_le (A : ℕ) {H R : ℝ} (hH : 0 ≤ H) (hsep : H^2 ≤ R) :
    H^(2*A+15) ≤ R^A*H^15 := by
  rw [pow_add,pow_mul]
  gcongr

/-- Twice as many integrations by parts leave arbitrary decay and only fifteen height powers. -/
theorem bound (A : ℕ) {H R D z : ℝ} (hR : 0 < R) (hH : 0 ≤ H) (hD : 0 ≤ D)
    (hsep : H^2 ≤ R) (hb : R^(2*A)*z ≤ D*H^(2*A+15)) :
    R^A*z ≤ D*H^15 := by
  have h := hb.trans (mul_le_mul_of_nonneg_left (height_power_le A hH hsep) hD)
  apply (mul_le_mul_iff_left₀ (pow_pos hR A)).mp
  rw [show 2*A=A+A by omega,pow_add] at h
  convert h using 1 <;> ring

end DirichletWeylBound.LargePhaseSeparation
