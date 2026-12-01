module
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Module.Field
import Mathlib.Data.EReal.Inv
import Mathlib.Tactic.Bound
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Bounded

set_option maxSynthPendingDepth 3

@[expose] public section
namespace DirichletWeylBound.BoundedConvexSequence

/-- An upper bounded real sequence with nonnegative second differences is decreasing. -/
theorem antitone (a : ℕ → ℝ) (B : ℝ) (hb : ∀ n, a n ≤ B)
    (hc : ∀ n, 0 ≤ a n - 2 * a (n+1) + a (n+2)) : Antitone a := by
  have hd : Monotone (fun n => a (n+1) - a n) := by
    apply monotone_nat_of_le_succ
    intro n
    have h := hc n
    have he : n+1+1=n+2 := by omega
    rw [he]
    linarith
  apply antitone_nat_of_succ_le
  intro k
  by_contra hk
  have hp : 0 < a (k+1) - a k := sub_pos.mpr (lt_of_not_ge hk)
  have hl (n : ℕ) : a k + n * (a (k+1) - a k) ≤ a (k+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := hd (show k ≤ k+n by omega)
      dsimp only at h
      rw [Nat.cast_succ]
      have he : k+(n+1)=k+n+1 := by omega
      rw [he]
      nlinarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((B-a k)/(a (k+1)-a k))
  have ht := (div_lt_iff₀ hp).mp hn
  have h := hl n
  have h' := hb (k+n)
  linarith

/-- Exponential upper growth controls the first ratio of a nonnegative log-convex sequence. -/
theorem first_le_of_logConvex (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (C R : ℝ) (hR : 0 ≤ R) (hb : ∀ n, a n ≤ C * R^n)
    (hc : ∀ n, a (n+1)^2 ≤ a n * a (n+2)) : a 1 ≤ R * a 0 := by
  rcases eq_or_lt_of_le hR with hR | hR
  · have h := hb 1
    simpa [← hR] using h
  · let b : ℕ → ℝ := fun n => a n / R^n
    have hpos (n : ℕ) : 0 ≤ b n := div_nonneg (ha n) (pow_nonneg hR.le n)
    have hbound (n : ℕ) : b n ≤ C := (div_le_iff₀ (pow_pos hR n)).mpr (hb n)
    have hconv (n : ℕ) : 0 ≤ b n - 2 * b (n+1) + b (n+2) := by
      have hden : (R^(n+1))^2 = R^n * R^(n+2) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        omega
      have hlog : b (n+1)^2 ≤ b n * b (n+2) := by
        dsimp only [b]
        rw [div_pow, hden, div_mul_div_comm]
        exact div_le_div_of_nonneg_right (hc n)
          (mul_nonneg (pow_nonneg hR.le n) (pow_nonneg hR.le (n+2)))
      have h := two_mul_le_add_of_sq_le_mul (hpos n) (hpos (n+2)) hlog
      linarith
    have h := antitone b C hbound hconv (show 0 ≤ 1 from Nat.zero_le 1)
    dsimp only [b] at h
    rw [pow_one, pow_zero, div_one] at h
    simpa only [mul_comm] using (div_le_iff₀ hR).mp h

end DirichletWeylBound.BoundedConvexSequence
