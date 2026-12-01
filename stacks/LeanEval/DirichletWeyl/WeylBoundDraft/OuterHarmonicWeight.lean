module

public import Mathlib.NumberTheory.Harmonic.Bounds

set_option maxSynthPendingDepth 3

@[expose] public section
namespace DirichletWeylBound.OuterHarmonicWeight
open Real

/-- A polynomially truncated outer cubic-AFE harmonic weight costs any positive conductor loss. -/
theorem sum_inv_le {Q L ε : ℝ} (hQ : 1 ≤ Q) (hL : 0 ≤ L) (hε : 0 < ε)
    (N : ℕ) (hN : (N : ℝ) ≤ Q^L) :
    (∑ d ∈ Finset.Icc 1 N, (d : ℝ)⁻¹) ≤ (1+L/ε)*Q^ε := by
  have hp : 1 ≤ Q^ε := Real.one_le_rpow hQ hε.le
  by_cases hn : N=0
  · subst N
    simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty]
    positivity
  have hn0 : (0 : ℝ) < N := by exact_mod_cast (Nat.pos_of_ne_zero hn)
  have hlog : Real.log N ≤ L*(Q^ε/ε) := by
    calc
      _ ≤ Real.log (Q^L) := Real.log_le_log hn0 hN
      _ = L*Real.log Q := Real.log_rpow (zero_lt_one.trans_le hQ) L
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.log_le_rpow_div (zero_le_one.trans hQ) hε) hL
  have hh := harmonic_le_one_add_log N
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hh
  calc
    _ ≤ 1+L*(Q^ε/ε) := hh.trans (add_le_add le_rfl hlog)
    _ ≤ Q^ε+L*(Q^ε/ε) := add_le_add hp le_rfl
    _ = _ := by ring

end DirichletWeylBound.OuterHarmonicWeight
