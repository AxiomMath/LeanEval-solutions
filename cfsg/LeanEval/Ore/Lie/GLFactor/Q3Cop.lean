module

public import Mathlib

/-!
# `X^N + X^{N-1} - 1` is coprime to its reverse in characteristic `3`
-/

public section

namespace CFSG.LeanEval.Ore

open Polynomial

variable {K : Type} [Field K]

theorem reverse_fN (m : ℕ) :
    ((X : K[X]) ^ (2*m+3) + X ^ (2*m+2) - 1).reverse = 1 + X - X ^ (2*m+3) := by
  have hd : ((X : K[X]) ^ (2*m+3) + X ^ (2*m+2) - 1).natDegree = 2*m+3 := by
    compute_degree!
  ext k
  rw [coeff_reverse, hd]
  simp only [coeff_sub, coeff_add, coeff_X_pow, coeff_one, coeff_X]
  by_cases hk : k ≤ 2*m+3
  · rw [Polynomial.revAt_le hk]
    by_cases h0 : k = 0
    · subst h0; simp
    by_cases h1 : k = 1
    · subst h1; simp
    by_cases h2 : k = 2*m+3
    · subst h2; simp
    · have e1 : 2*m+3-k ≠ 2*m+3 := by omega
      have e2 : 2*m+3-k ≠ 2*m+2 := by omega
      have e3 : 2*m+3-k ≠ 0 := by omega
      have e4 : (0 : ℕ) ≠ k := fun e => h0 e.symm
      have e5 : (1 : ℕ) ≠ k := fun e => h1 e.symm
      simp [e1, e2, e3, e4, e5, h2, h0]
  · rw [Polynomial.revAt_eq_self_of_lt (by omega)]
    have e1 : k ≠ 2*m+3 := by omega
    have e2 : k ≠ 2*m+2 := by omega
    have e3 : k ≠ 0 := by omega
    have e5 : k ≠ 1 := by omega
    simp [e1, e2, e3, e5, Ne.symm e3, Ne.symm e5]

theorem coprime_fN (h3 : (3 : K) = 0) (m : ℕ) :
    IsCoprime ((X : K[X]) ^ (2*m+3) + X ^ (2*m+2) - 1)
      (((X : K[X]) ^ (2*m+3) + X ^ (2*m+2) - 1).reverse) := by
  rw [reverse_fN, isCoprime_iff_aeval_ne_zero]
  intro A _ _ _ a
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  simp only [map_sub, map_add, map_pow, aeval_X, map_one] at h1 h2
  have h3A : (3 : A) = 0 := by
    have h : (algebraMap K A) 3 = 0 := by rw [h3, map_zero]
    rwa [map_ofNat] at h
  have h2A : (2 : A) ≠ 0 := by
    intro h; have : (1 : A) = 0 := by linear_combination h3A - h
    exact one_ne_zero this
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at h1
  have e1 : a ^ (2*m+2) + a = 0 := by linear_combination h1 + h2
  have e2 : a ^ (2*m+1) = -1 := by
    have : a * (a ^ (2*m+1) + 1) = 0 := by linear_combination e1
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h ha0
    · linear_combination h
  have e3 : a ^ (2*m+2) = -a := by linear_combination e1
  have e4 : a ^ (2*m+3) = -a ^ 2 := by
    calc a ^ (2*m+3) = a ^ (2*m+1) * a ^ 2 := by ring
      _ = -a ^ 2 := by rw [e2]; ring
  have e5 : (a - 1) ^ 2 = 0 := by
    linear_combination (-1 : A) * h1 + e4 + e3 - a * h3A
  have ha1 : a = 1 := by
    have := pow_eq_zero_iff (two_ne_zero) |>.1 e5
    linear_combination this
  rw [ha1, one_pow] at e2
  apply h2A
  linear_combination e2

end CFSG.LeanEval.Ore
