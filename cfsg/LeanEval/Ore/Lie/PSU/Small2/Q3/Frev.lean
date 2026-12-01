module

public import LeanEval.Ore.Lie.PSU.Small2.Defs

/-! `frev` of products of linear factors, and coprimality of linear factors. -/

public section

namespace CFSG.LeanEval.Ore.SUn.Small2.Q3

open Polynomial CFSG.LeanEval.Ore.SUn.Small2

variable {K : Type*} [Field K]

theorem frev_mul (p q : K[X]) (hp : p.coeff 0 ≠ 0) (hq : q.coeff 0 ≠ 0) :
    frev (p * q) = frev p * frev q := by
  have hp0 : p ≠ 0 := fun h => hp (by simp [h])
  have hq0 : q ≠ 0 := fun h => hq (by simp [h])
  unfold frev
  rw [Polynomial.mul_coeff_zero, Polynomial.reverse_mul_of_domain, mul_inv, C_mul]
  ring

theorem frev_X_sub_C (a : K) (ha : a ≠ 0) : frev (X - C a) = X - C a⁻¹ := by
  have h1 : (X - C a : K[X]).coeff 0 = -a := by simp
  have h2 : (X - C a : K[X]).reverse = 1 - C a * X := by
    rw [sub_eq_add_neg, ← C_neg, Polynomial.reverse_add_C]
    have hX : (X : K[X]).reverse = 1 := by
      ext n
      rw [Polynomial.coeff_reverse, Polynomial.natDegree_X, Polynomial.coeff_one]
      rcases n with _ | _ | n
      · rw [Polynomial.revAt_le (by norm_num)]; simp [Polynomial.coeff_X]
      · rw [Polynomial.revAt_le (by norm_num)]; simp [Polynomial.coeff_X]
      · rw [Polynomial.revAt_eq_self_of_lt (by omega)]; simp [Polynomial.coeff_X]
    simp [sub_eq_add_neg, hX]
  unfold frev
  rw [h1, h2]
  have : (C (-a)⁻¹ : K[X]) * (1 - C a * X) = X - C a⁻¹ := by
    have e1 : (C (-a)⁻¹ : K[X]) = - C a⁻¹ := by rw [inv_neg, C_neg]
    rw [e1]
    have e2 : (C a⁻¹ : K[X]) * C a = 1 := by rw [← C_mul, inv_mul_cancel₀ ha, C_1]
    calc -C a⁻¹ * (1 - C a * X) = -C a⁻¹ + (C a⁻¹ * C a) * X := by ring
      _ = X - C a⁻¹ := by rw [e2]; ring
  exact this

theorem coprime_X_sub_C {a b : K} (h : a ≠ b) : IsCoprime (X - C a : K[X]) (X - C b) := by
  refine ⟨C (b - a)⁻¹, -C (b - a)⁻¹, ?_⟩
  have : (C (b - a)⁻¹ : K[X]) * C (b - a) = 1 := by
    rw [← C_mul, inv_mul_cancel₀ (sub_ne_zero.2 (Ne.symm h)), C_1]
  calc C (b - a)⁻¹ * (X - C a) + -C (b - a)⁻¹ * (X - C b)
      = C (b - a)⁻¹ * (C b - C a) := by ring
    _ = 1 := by rw [← C_sub]; exact this

end CFSG.LeanEval.Ore.SUn.Small2.Q3
