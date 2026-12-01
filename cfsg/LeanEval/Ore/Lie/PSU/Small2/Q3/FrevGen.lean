module

public import LeanEval.Ore.Lie.PSU.Small2.Q3.Frev

/-! General facts about `frev` for polynomials with nonzero constant term. -/

public section

namespace CFSG.LeanEval.Ore.SUn.Small2.Q3

open Polynomial CFSG.LeanEval.Ore.SUn.Small2

variable {K : Type*} [Field K]

theorem natTrailingDegree_zero' {p : K[X]} (h : p.coeff 0 ≠ 0) : p.natTrailingDegree = 0 :=
  natTrailingDegree_eq_zero.2 (Or.inr h)

theorem natDegree_reverse_of {p : K[X]} (h : p.coeff 0 ≠ 0) : p.reverse.natDegree = p.natDegree := by
  have := natDegree_eq_reverse_natDegree_add_natTrailingDegree p
  rw [natTrailingDegree_zero' h] at this
  omega

theorem leadingCoeff_reverse_of {p : K[X]} (h : p.coeff 0 ≠ 0) :
    p.reverse.leadingCoeff = p.coeff 0 := by
  rw [reverse_leadingCoeff, trailingCoeff, natTrailingDegree_zero' h]

theorem frev_monic {p : K[X]} (h : p.coeff 0 ≠ 0) : (frev p).Monic := by
  unfold frev Monic
  rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_reverse_of h, inv_mul_cancel₀ h]

theorem natDegree_frev {p : K[X]} (h : p.coeff 0 ≠ 0) : (frev p).natDegree = p.natDegree := by
  unfold frev
  rw [natDegree_C_mul (inv_ne_zero h), natDegree_reverse_of h]

theorem frev_coeff_zero {p : K[X]} (hm : p.Monic) (h : p.coeff 0 ≠ 0) :
    (frev p).coeff 0 = (p.coeff 0)⁻¹ := by
  unfold frev
  rw [coeff_C_mul, coeff_zero_reverse, hm.leadingCoeff, mul_one]

theorem frev_pow {p : K[X]} (h : p.coeff 0 ≠ 0) (n : ℕ) : frev (p ^ n) = frev p ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; unfold frev; rw [coeff_one_zero, inv_one, C_1, one_mul, ← C_1, reverse_C]
  | succ n ih =>
    rw [pow_succ, frev_mul _ _ (by rw [coeff_zero_eq_eval_zero, eval_pow]; simpa [coeff_zero_eq_eval_zero] using pow_ne_zero n h) h, ih, pow_succ]

end CFSG.LeanEval.Ore.SUn.Small2.Q3
