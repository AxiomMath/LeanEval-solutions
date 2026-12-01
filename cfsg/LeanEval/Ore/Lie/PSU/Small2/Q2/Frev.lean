module

public import LeanEval.Ore.Lie.PSU.Small2.Defs
public import LeanEval.Ore.Lie.PSU.Small2.Q2.FamCop
public import Mathlib.Tactic.ComputeDegree

/-!
`frev` of the basic polynomials of the `q = 2` families, and its multiplicativity.
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Small2.Q2

open Polynomial CFSG.LeanEval.Ore.SUn.Small2

variable {K : Type*} [Field K]

theorem reverse_coeff_of_natDegree (p : K[X]) (d : ℕ) (hd : p.natDegree = d) (n : ℕ) :
    p.reverse.coeff n = if n ≤ d then p.coeff (d - n) else 0 := by
  rw [coeff_reverse, hd]
  by_cases h : n ≤ d
  · rw [if_pos h, revAt_le h]
  · rw [if_neg h, revAt_eq_self_of_lt (by omega)]
    exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem frev_mul {p q : K[X]} (hp : p.coeff 0 ≠ 0) (hq : q.coeff 0 ≠ 0) :
    frev (p * q) = frev p * frev q := by
  rw [frev, frev, frev, Polynomial.reverse_mul_of_domain, mul_coeff_zero, mul_inv, C_mul]
  ring

theorem frev_pow {p : K[X]} (hp : p.coeff 0 ≠ 0) (n : ℕ) : frev (p ^ n) = frev p ^ n := by
  induction n with
  | zero =>
    have h1 : (1 : K[X]).reverse = 1 := by simpa using reverse_C (1 : K)
    simp [frev, h1]
  | succ n ih =>
    have : (p ^ n).coeff 0 ≠ 0 := by
      rw [coeff_zero_eq_eval_zero, eval_pow]
      exact pow_ne_zero _ (by rwa [← coeff_zero_eq_eval_zero])
    rw [pow_succ, frev_mul this hp, ih, pow_succ]

section lam

variable (lam : K) (hl : lam ^ 2 + lam + 1 = 0) (h2 : (2 : K) = 0)

include hl h2 in
theorem lam_mul : lam * (lam + 1) = 1 := by linear_combination hl - h2

include hl h2 in
theorem lam_inv : lam⁻¹ = lam + 1 := by
  have := lam_mul lam hl h2
  exact inv_eq_of_mul_eq_one_right this

include hl h2 in
theorem lam1_inv : (lam + 1)⁻¹ = lam := by
  have := lam_mul lam hl h2
  exact inv_eq_of_mul_eq_one_right (by rw [mul_comm]; exact this)

end lam


section frevs

variable (lam : K) (hl : lam ^ 2 + lam + 1 = 0) (h2 : (2 : K) = 0)

theorem frev_pc3 : frev (pc3 lam) = pc3r lam := by
  have hd : (pc3 lam).natDegree = 3 := by unfold pc3; compute_degree!
  have hc0 : (pc3 lam).coeff 0 = 1 := by simp [pc3, coeff_X, coeff_one, coeff_X_pow, add_mul, one_mul, coeff_add, coeff_C_mul]
  ext n
  rw [frev, coeff_C_mul, reverse_coeff_of_natDegree _ 3 hd, hc0]
  by_cases h : n ≤ 3
  · interval_cases n <;> simp [pc3, pc3r, coeff_X, coeff_one, coeff_X_pow, add_mul, one_mul, coeff_add, coeff_C_mul]
  · rw [if_neg h]
    simp [pc3r, coeff_X, coeff_one, coeff_X_pow, add_mul, one_mul, coeff_add, coeff_C_mul, show n ≠ 0 by omega, show n ≠ 1 by omega,
      show n ≠ 2 by omega, show n ≠ 3 by omega, show 0 ≠ n by omega, show 1 ≠ n by omega,
      show 2 ≠ n by omega, show 3 ≠ n by omega]

theorem frev_pc3r : frev (pc3r lam) = pc3 lam := by
  have hd : (pc3r lam).natDegree = 3 := by unfold pc3r; compute_degree!
  have hc0 : (pc3r lam).coeff 0 = 1 := by simp [pc3r, coeff_X, coeff_one, coeff_X_pow, add_mul, one_mul, coeff_add, coeff_C_mul]
  ext n
  rw [frev, coeff_C_mul, reverse_coeff_of_natDegree _ 3 hd, hc0]
  by_cases h : n ≤ 3
  · interval_cases n <;> simp [pc3, pc3r, coeff_X, coeff_one, coeff_X_pow, add_mul, one_mul, coeff_add, coeff_C_mul]
  · rw [if_neg h]
    simp [pc3, coeff_X, coeff_one, coeff_X_pow, add_mul, one_mul, coeff_add, coeff_C_mul, show n ≠ 0 by omega, show n ≠ 1 by omega,
      show n ≠ 2 by omega, show n ≠ 3 by omega, show 0 ≠ n by omega, show 1 ≠ n by omega,
      show 2 ≠ n by omega, show 3 ≠ n by omega]

theorem frev_pd4 : frev (pd4 lam) = pd4r lam := by
  have hd : (pd4 lam).natDegree = 4 := by unfold pd4; compute_degree!
  have hc0 : (pd4 lam).coeff 0 = 1 := by simp [pd4, coeff_X, coeff_one, coeff_X_pow, add_mul, one_mul, coeff_add, coeff_C_mul]
  ext n
  rw [frev, coeff_C_mul, reverse_coeff_of_natDegree _ 4 hd, hc0]
  by_cases h : n ≤ 4
  · interval_cases n <;> simp [pd4, pd4r, coeff_X, coeff_one, coeff_X_pow, add_mul, one_mul, coeff_add, coeff_C_mul]
  · rw [if_neg h]
    simp [pd4r, coeff_X, coeff_one, coeff_X_pow, add_mul, one_mul, coeff_add, coeff_C_mul, show n ≠ 0 by omega, show n ≠ 1 by omega,
      show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega, show 0 ≠ n by omega,
      show 1 ≠ n by omega, show 2 ≠ n by omega, show 3 ≠ n by omega, show 4 ≠ n by omega]

theorem frev_pA1 : frev (pA1 lam) = pA1 lam := by
  have hd : (pA1 lam).natDegree = 2 := by unfold pA1; compute_degree!
  have hc0 : (pA1 lam).coeff 0 = 1 := by simp [pA1, coeff_X, coeff_one, coeff_X_pow, add_mul, one_mul, coeff_add, coeff_C_mul]
  ext n
  rw [frev, coeff_C_mul, reverse_coeff_of_natDegree _ 2 hd, hc0]
  by_cases h : n ≤ 2
  · interval_cases n <;> simp [pA1, coeff_X, coeff_one, coeff_X_pow, add_mul, one_mul, coeff_add, coeff_C_mul]
  · rw [if_neg h]
    simp [pA1, coeff_X, coeff_one, coeff_X_pow, add_mul, one_mul, coeff_add, coeff_C_mul, show n ≠ 0 by omega, show n ≠ 1 by omega,
      show n ≠ 2 by omega, show 0 ≠ n by omega, show 1 ≠ n by omega, show 2 ≠ n by omega]

theorem frev_pA2 : frev (pA2 lam) = pA2 lam := by
  have hd : (pA2 lam).natDegree = 2 := by unfold pA2; compute_degree!
  have hc0 : (pA2 lam).coeff 0 = 1 := by simp [pA2, coeff_X, coeff_one, coeff_X_pow, add_mul, one_mul, coeff_add, coeff_C_mul]
  ext n
  rw [frev, coeff_C_mul, reverse_coeff_of_natDegree _ 2 hd, hc0]
  by_cases h : n ≤ 2
  · interval_cases n <;> simp [pA2, coeff_X, coeff_one, coeff_X_pow, add_mul, one_mul, coeff_add, coeff_C_mul]
  · rw [if_neg h]
    simp [pA2, coeff_X, coeff_one, coeff_X_pow, add_mul, one_mul, coeff_add, coeff_C_mul, show n ≠ 0 by omega, show n ≠ 1 by omega,
      show n ≠ 2 by omega, show 0 ≠ n by omega, show 1 ≠ n by omega, show 2 ≠ n by omega]

include hl h2 in
theorem frev_pB1 : frev (pB1 lam) = pE2 lam := by
  have hd : (pB1 lam).natDegree = 2 := by unfold pB1; compute_degree!
  have hc0 : (pB1 lam).coeff 0 = lam := by simp [pB1, coeff_X, coeff_C, coeff_X_pow, add_mul, one_mul, coeff_add, coeff_C_mul]
  ext n
  rw [frev, coeff_C_mul, reverse_coeff_of_natDegree _ 2 hd, hc0, lam_inv lam hl h2]
  by_cases h : n ≤ 2
  · interval_cases n <;> simp [pB1, pE2, coeff_X, coeff_C, coeff_X_pow, add_mul, one_mul, coeff_add, coeff_C_mul, coeff_one] <;> first | done | (rw [mul_comm]; exact lam_mul lam hl h2) | linear_combination hl - h2
  · rw [if_neg h]
    simp [pE2, coeff_X, coeff_C, coeff_X_pow, add_mul, one_mul, coeff_add, coeff_C_mul, show n ≠ 0 by omega, show n ≠ 1 by omega,
      show n ≠ 2 by omega, show 0 ≠ n by omega, show 1 ≠ n by omega, show 2 ≠ n by omega]
    <;> first | done | (rw [Polynomial.coeff_one]; split_ifs <;> first | omega | rfl)

include hl h2 in
theorem frev_pB2 : frev (pB2 lam) = pE1 lam := by
  have hd : (pB2 lam).natDegree = 2 := by unfold pB2; compute_degree!
  have hc0 : (pB2 lam).coeff 0 = lam + 1 := by simp [pB2, coeff_X, coeff_C, coeff_X_pow, add_mul, one_mul, coeff_add, coeff_C_mul]
  ext n
  rw [frev, coeff_C_mul, reverse_coeff_of_natDegree _ 2 hd, hc0, lam1_inv lam hl h2]
  by_cases h : n ≤ 2
  · interval_cases n <;> simp [pB2, pE1, coeff_X, coeff_C, coeff_X_pow, add_mul, one_mul, coeff_add, coeff_C_mul, coeff_one] <;> first | done | (rw [mul_comm]; exact lam_mul lam hl h2) | linear_combination hl - h2
  · rw [if_neg h]
    simp [pE1, coeff_X, coeff_C, coeff_X_pow, add_mul, one_mul, coeff_add, coeff_C_mul, show n ≠ 0 by omega, show n ≠ 1 by omega,
      show n ≠ 2 by omega, show 0 ≠ n by omega, show 1 ≠ n by omega, show 2 ≠ n by omega]
    <;> first | done | (rw [Polynomial.coeff_one]; split_ifs <;> first | omega | rfl)

end frevs

end CFSG.LeanEval.Ore.SUn.Small2.Q2
