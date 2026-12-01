module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.Ring.Abs

/-!
# Cassels helper: Schur's theorem

A nonconstant integer polynomial has a root modulo arbitrarily large primes.
-/

@[expose] public section

set_option autoImplicit false

namespace AbsoluteProfiniteRigidity.Submission.D1

open Polynomial

/-- Schur's theorem: a nonconstant integer polynomial has a root modulo arbitrarily large primes. -/
theorem exists_prime_gt_dvd_eval (P : ℤ[X]) (hP : 0 < P.natDegree) (M : ℕ) :
    ∃ p : ℕ, p.Prime ∧ M < p ∧ ∃ n : ℤ, (p : ℤ) ∣ P.eval n := by
  by_cases hc : P.eval 0 = 0
  · obtain ⟨p, hMp, hp⟩ := Nat.exists_infinite_primes (M + 1)
    exact ⟨p, hp, by omega, 0, by rw [hc]; exact dvd_zero _⟩
  set c := P.eval 0 with hcdef
  set m : ℤ := c * (M.factorial : ℤ) with hm
  have hm0 : m ≠ 0 := mul_ne_zero hc (by exact_mod_cast (Nat.factorial_pos M).ne')
  set Q : ℤ[X] := P.comp (C m * X) with hQ
  have hQdeg : Q.natDegree ≠ 0 := by
    rw [hQ, natDegree_comp, natDegree_C_mul_X _ hm0]
    simp only [mul_one]
    exact hP.ne'
  haveI := Polynomial.tendstoCofinite_of_natDegree_ne_zero Q hQdeg
  have hfin' : {y : ℤ | |Q.eval y| ≤ |c|}.Finite := by
    have : {y : ℤ | |Q.eval y| ≤ |c|} = (fun x => Q.eval x) ⁻¹' (Set.Icc (-|c|) |c|) := by
      ext y; simp [abs_le]
    rw [this]
    exact Filter.TendstoCofinite.finite_preimage (fun x => Q.eval x) (Set.finite_Icc _ _)
  obtain ⟨y, -, hy⟩ := (Set.infinite_univ.diff hfin').nonempty
  simp only [Set.mem_setOf_eq, not_le] at hy
  have hQy : Q.eval y = P.eval (m * y) := by simp [hQ, eval_comp]
  obtain ⟨k, hk⟩ := Polynomial.sub_dvd_eval_sub (m * y) 0 P
  rw [sub_zero] at hk
  set w : ℤ := 1 + (M.factorial : ℤ) * (y * k) with hw
  have hPw : P.eval (m * y) = c * w := by
    have : P.eval (m * y) = c + m * y * k := by rw [← hcdef] at hk; linarith
    rw [this, hw, hm]; ring
  have hwabs : 1 < |w| := by
    rw [hQy, hPw, abs_mul] at hy
    have hcpos : 0 < |c| := abs_pos.2 hc
    by_contra hle
    have hle := not_lt.1 hle
    nlinarith
  have hw1 : w.natAbs ≠ 1 := by
    intro h
    have : |w| = 1 := by rw [Int.abs_eq_natAbs, h]; rfl
    linarith
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hw1
  have hqw : (q : ℤ) ∣ w := Int.natCast_dvd.2 hqd
  refine ⟨q, hq, ?_, m * y, ?_⟩
  · by_contra hle
    have hle := not_lt.1 hle
    have h1 : (q : ℤ) ∣ (M.factorial : ℤ) := by exact_mod_cast Nat.dvd_factorial hq.pos hle
    have h2 : (q : ℤ) ∣ 1 := by
      have : (q : ℤ) ∣ (M.factorial : ℤ) * (y * k) := dvd_mul_of_dvd_left h1 _
      have hh : (q : ℤ) ∣ 1 + (M.factorial : ℤ) * (y * k) := by rw [← hw]; exact hqw
      exact (Int.dvd_add_left this).1 hh
    have := Int.eq_one_of_dvd_one (by positivity) h2
    have := hq.one_lt
    omega
  · rw [hPw]; exact dvd_mul_of_dvd_right hqw _

end AbsoluteProfiniteRigidity.Submission.D1
