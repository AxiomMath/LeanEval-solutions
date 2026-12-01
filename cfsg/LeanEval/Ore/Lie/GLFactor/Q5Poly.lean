module

public import Mathlib

/-!
# Polynomial facts for the `q = 5`, `n` even mixed tower: `f = (X - 2)^m · ψ`, `ψ = X² - 3X + 4`
-/

public section

namespace CFSG.LeanEval.Ore

open Polynomial

variable {K : Type} [Field K]

/-- the quadratic block `ψ = X² - 3X + 4` (irreducible over `F₅`). -/
@[expose] noncomputable def psi5 (K : Type) [Field K] : K[X] := X ^ 2 - 3 * X + 4

theorem isCoprime_X_sub_C_of_eval {g : K[X]} {a : K} (h : g.eval a ≠ 0) : IsCoprime g (X - C a) := by
  have h1 := Polynomial.modByMonic_add_div g (X - C a)
  rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at h1
  refine ⟨C (g.eval a)⁻¹, -(C (g.eval a)⁻¹ * (g /ₘ (X - C a))), ?_⟩
  have hc : C (g.eval a)⁻¹ * C (g.eval a) = 1 := by rw [← C_mul, inv_mul_cancel₀ h, C_1]
  linear_combination (-C (g.eval a)⁻¹) * h1 + hc

theorem reverse_X_sub_C' (b : K) : (X - C b : K[X]).reverse = 1 - C b * X := by
  have h : (X - C b : K[X]).natDegree = 1 := natDegree_X_sub_C b
  ext i
  rw [coeff_reverse, h]
  rcases i with _ | _ | i
  · rw [revAt_le (by omega)]
    simp [coeff_one, coeff_X]
  · rw [revAt_le (by omega)]
    simp [coeff_one, coeff_X]
  · rw [revAt_eq_self_of_lt (by omega)]
    simp [coeff_one, coeff_X]

theorem reverse_pow_X_sub_C (b : K) (m : ℕ) : ((X - C b : K[X]) ^ m).reverse = (1 - C b * X) ^ m := by
  induction m with
  | zero => simpa using reverse_C (1 : K)
  | succ m ih => rw [pow_succ, Polynomial.reverse_mul_of_domain, ih, reverse_X_sub_C', pow_succ]

theorem reverse_psi5 : (psi5 K).reverse = 4 * X ^ 2 - 3 * X + 1 := by
  have hd : (psi5 K).natDegree = 2 := by unfold psi5; compute_degree!
  have e3 : (C (3 : K) : K[X]) = 3 := map_ofNat C 3
  have e4 : (C (4 : K) : K[X]) = 4 := map_ofNat C 4
  have hm : psi5 K = C 1 * X ^ 2 + C (-3) * X ^ 1 + C 4 * X ^ 0 := by
    unfold psi5; simp only [map_neg, e3, e4, map_one]; ring
  rw [Polynomial.reverse, hd, hm, reflect_add, reflect_add, reflect_C_mul_X_pow, reflect_C_mul_X_pow,
    reflect_C_mul_X_pow, revAt_le (show 2 ≤ 2 from le_rfl), revAt_le (show 1 ≤ 2 by norm_num),
    revAt_le (show 0 ≤ 2 by norm_num)]
  simp only [map_neg, e3, e4, map_one]
  ring

theorem coprime_f5 (h5 : (5 : K) = 0) (m : ℕ) :
    IsCoprime ((X - C 2 : K[X]) ^ m * psi5 K) (((X - C 2 : K[X]) ^ m * psi5 K).reverse) := by
  have h5' : (5 : K[X]) = 0 := by
    rw [← map_ofNat (C : K →+* K[X]) 5, h5, map_zero]
  rw [Polynomial.reverse_mul_of_domain, reverse_pow_X_sub_C, reverse_psi5]
  have hA : IsCoprime (X - C 2 : K[X]) (1 - C 2 * X) := by
    refine (isCoprime_X_sub_C_of_eval (g := 1 - C 2 * X) (a := 2) ?_).symm
    intro h
    simp at h
    have : (1 : K) = 0 := by linear_combination (-2) * h - h5
    exact one_ne_zero this
  have hB : IsCoprime (X - C 2 : K[X]) (4 * X ^ 2 - 3 * X + 1) := by
    refine (isCoprime_X_sub_C_of_eval (g := 4 * X ^ 2 - 3 * X + 1) (a := 2) ?_).symm
    intro h
    simp at h
    have : (1 : K) = 0 := by linear_combination h - 2 * h5
    exact one_ne_zero this
  have hC0 : IsCoprime (psi5 K) (X - C 3) := by
    refine isCoprime_X_sub_C_of_eval (g := psi5 K) (a := 3) ?_
    intro h
    simp [psi5] at h
    have : (1 : K) = 0 := by linear_combination 4 * h - 3 * h5
    exact one_ne_zero this
  have hlin : (1 - C 2 * X : K[X]) = C (-2) * (X - C 3) := by
    have h6 : C (6 : K) = 1 := by
      have : (6 : K) = 1 := by linear_combination h5
      rw [this, C_1]
    have e6 : (C (6 : K) : K[X]) = C 2 * C 3 := by rw [← C_mul]; norm_num
    rw [map_neg]
    linear_combination e6 - h6
  have hC : IsCoprime (psi5 K) (1 - C 2 * X) := by
    rw [hlin]
    have hne : (-2 : K) ≠ 0 := neg_ne_zero.2 fun h => by
      have : (1 : K) = 0 := by linear_combination h5 - 2 * h
      exact one_ne_zero this
    exact IsCoprime.mul_right ⟨0, C ((-2 : K)⁻¹), by
      rw [zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ hne, C_1]⟩ hC0
  have hD : IsCoprime (psi5 K) (4 * X ^ 2 - 3 * X + 1) := by
    refine ⟨4 * X + 2, 4 * X + 3, ?_⟩
    unfold psi5
    linear_combination (4 * X ^ 3 - 2 * X ^ 2 + X + 2 : K[X]) * h5'
  exact (hA.pow.mul_right hB.pow_left).mul_left ((hC.pow_right).mul_right hD)

end CFSG.LeanEval.Ore
