module

public import LeanEval.Ore.Lie.PSU.Small2.Q2.Nil
public import Mathlib.Tactic.Module

/-!
Matrices over `F₄` (any field with four elements) in `SL₃` with a quadratic relation.
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Small2.Q2

open Matrix Polynomial

variable {K : Type*} [Field K] [Fintype K]

theorem two_eq_zero_of_card4 (hK : Fintype.card K = 4) : (2 : K) = 0 := by
  have h := FiniteField.cast_card_eq_zero K
  rw [hK] at h
  have h4 : (2 : K) * 2 = 0 := by
    have : ((4 : ℕ) : K) = 2 * 2 := by norm_num
    rw [← this]; exact h
  rcases mul_eq_zero.1 h4 with h | h <;> exact h

theorem cayley_three (M : Matrix (Fin 3) (Fin 3) K) :
    M * M * M - tr3 M • (M * M) + c2m3 M • M - det3 M • (1 : Matrix (Fin 3) (Fin 3) K) = 0 := by
  have h := Matrix.aeval_self_charpoly M
  rw [charpoly_three] at h
  simpa [aeval_X, aeval_C, pow_succ, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_assoc]
    using h


theorem tr3_sq (M : Matrix (Fin 3) (Fin 3) K) :
    tr3 (M * M) = tr3 M ^ 2 - 2 * c2m3 M := by
  simp only [tr3, c2m3, Matrix.mul_apply, Fin.sum_univ_three]
  ring

theorem det3_eq' (M : Matrix (Fin 3) (Fin 3) K) : det3 M = M.det := by
  rw [Matrix.det_fin_three, det3]; ring

theorem tr3_one : tr3 (1 : Matrix (Fin 3) (Fin 3) K) = 3 := by
  simp [tr3]; norm_num

/-- a nonscalar `3 × 3` matrix of determinant one over a field with four elements satisfying a
quadratic relation is `a + N` with `N² = 0` -/
theorem quad_form (hK : Fintype.card K = 4) (M : Matrix (Fin 3) (Fin 3) K) (hdet : M.det = 1)
    (hns : ∀ c : K, M ≠ c • 1) (s t : K) (h : M * M = s • M + t • (1 : Matrix (Fin 3) (Fin 3) K)) :
    ∃ a : K, a ≠ 0 ∧ (M - a • (1 : Matrix (Fin 3) (Fin 3) K)) * (M - a • 1) = 0 := by
  have h2 := two_eq_zero_of_card4 hK
  set τ := tr3 M with hτ
  set γ := c2m3 M with hγ
  have hδ : det3 M = 1 := by rw [det3_eq', hdet]
  have hCH := cayley_three M
  rw [hδ] at hCH
  have e3 : M * M * M = (s * s + t) • M + (s * t) • (1 : Matrix (Fin 3) (Fin 3) K) := by
    rw [h, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, h]
    module
  rw [e3, h] at hCH
  have hmain : (s * s + t - τ * s + γ) • M + (s * t - τ * t - 1) • (1 : Matrix (Fin 3) (Fin 3) K) = 0 := by
    rw [← hCH]; module
  set α := s * s + t - τ * s + γ with hα
  set β := s * t - τ * t - 1 with hβ
  have hα0 : α = 0 := by
    by_contra hne
    apply hns (-(β / α))
    have : α • M = -(β • (1 : Matrix (Fin 3) (Fin 3) K)) := eq_neg_of_add_eq_zero_left hmain
    have hM : M = α⁻¹ • (α • M) := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
    rw [hM, this, smul_neg, smul_smul, ← neg_smul]
    congr 1
    field_simp
  rw [hα0, zero_smul, zero_add] at hmain
  have hβ0 : β = 0 := by
    have := hmain
    rcases smul_eq_zero.1 this with h' | h'
    · exact h'
    · exact absurd h' one_ne_zero
  -- trace relation
  have htr : τ ^ 2 = s * τ + t := by
    have h1 := congrArg tr3 h
    rw [tr3_sq] at h1
    have h3 : tr3 (s • M + t • (1 : Matrix (Fin 3) (Fin 3) K)) = s * τ + t * 3 := by
      simp [tr3, hτ, Finset.sum_add_distrib]; ring
    rw [h3] at h1
    have h3' : (3 : K) = 1 := by linear_combination h2
    rw [h3'] at h1
    linear_combination h1 + (c2m3 M) * h2
  -- s = 0
  have ht0 : t ≠ 0 := by
    intro h0
    rw [hβ, h0] at hβ0
    simp at hβ0
  set c := s + τ with hc
  have htc : t * c = 1 := by
    rw [hc]; linear_combination hβ0 + (t * τ) * h2
  have hc0 : c ≠ 0 := by
    intro h0; rw [h0, mul_zero] at htc; exact zero_ne_one htc
  have hc3 : c ^ 3 = 1 := by
    have := FiniteField.pow_card_sub_one_eq_one c hc0
    rwa [hK] at this
  have hs0 : s = 0 := by
    have hq : c * c + s * c + t = 0 := by
      rw [hc]; linear_combination htr + (s * s + 2 * s * τ + t) * h2
    have hsc : s * (c * c) = 0 := by
      linear_combination c * hq - hc3 - htc - h2
    rcases mul_eq_zero.1 hsc with h' | h'
    · exact h'
    · exact absurd (mul_self_eq_zero.1 h') hc0
  subst hs0
  have ht4 : t ^ 4 = t := by
    have := FiniteField.pow_card t
    rwa [hK] at this
  refine ⟨t ^ 2, pow_ne_zero 2 ht0, ?_⟩
  have hexp : (M - t ^ 2 • (1 : Matrix (Fin 3) (Fin 3) K)) * (M - t ^ 2 • 1) =
      M * M - (2 * t ^ 2) • M + (t ^ 2 * t ^ 2) • (1 : Matrix (Fin 3) (Fin 3) K) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one]
    module
  rw [hexp, h, show 2 * t ^ 2 = 0 by rw [h2, zero_mul], show t ^ 2 * t ^ 2 = t by
    rw [← pow_add]; exact ht4]
  simp only [zero_smul, zero_add, sub_zero]
  rw [← add_smul, show t + t = 0 by linear_combination t * h2, zero_smul]

end CFSG.LeanEval.Ore.SUn.Small2.Q2
