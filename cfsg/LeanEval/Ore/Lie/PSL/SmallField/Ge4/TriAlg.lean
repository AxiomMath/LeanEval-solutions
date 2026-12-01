module

public import LeanEval.Ore.Lie.PSL.SmallField.Ge4.CycRev
public import Mathlib.LinearAlgebra.Matrix.Block

public section

namespace CFSG.LeanEval.Ore

open Matrix Polynomial

variable {K : Type*} [Field K]

theorem ut_mul {m : ℕ} {M N : Matrix (Fin m) (Fin m) K}
    (hM : ∀ i j : Fin m, j < i → M i j = 0) (hN : ∀ i j : Fin m, j < i → N i j = 0) :
    (∀ i j : Fin m, j < i → (M * N) i j = 0) ∧ ∀ i, (M * N) i i = M i i * N i i := by
  have hd : ∀ i, (M * N) i i = M i i * N i i := by
    intro i
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with h | h
      · rw [hM i k h, zero_mul]
      · rw [hN k i h, mul_zero]
    · simp
  refine ⟨fun i j hji => ?_, hd⟩
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k < i
  · rw [hM i k hk, zero_mul]
  · rw [hN k j (lt_of_lt_of_le hji (not_lt.1 hk)), mul_zero]

theorem ut_pow {m : ℕ} {M : Matrix (Fin m) (Fin m) K} (hM : ∀ i j : Fin m, j < i → M i j = 0) (k : ℕ) :
    (∀ i j : Fin m, j < i → (M ^ k) i j = 0) ∧ ∀ i, (M ^ k) i i = (M i i) ^ k := by
  induction k with
  | zero => exact ⟨fun i j h => by simp [Matrix.one_apply, h.ne'], fun i => by simp⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    obtain ⟨h3, h4⟩ := ut_mul h1 hM
    refine ⟨fun i j h => by rw [pow_succ]; exact h3 i j h, fun i => ?_⟩
    rw [pow_succ, h4, h2, pow_succ]

theorem ut_aeval {m : ℕ} {M : Matrix (Fin m) (Fin m) K} (hM : ∀ i j : Fin m, j < i → M i j = 0)
    (p : K[X]) :
    (∀ i j : Fin m, j < i → (aeval M p) i j = 0) ∧ ∀ i, (aeval M p) i i = p.eval (M i i) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    exact ⟨fun i j h => by rw [map_add]; simp [hp.1 i j h, hq.1 i j h],
      fun i => by rw [map_add, Matrix.add_apply, hp.2, hq.2, eval_add]⟩
  | monomial k a =>
    obtain ⟨h1, h2⟩ := ut_pow hM k
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, eval_monomial]
    refine ⟨fun i j h => ?_, fun i => ?_⟩
    · rw [Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, h1 i j h, smul_zero]
    · rw [Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, h2, smul_eq_mul]

theorem ut_inv {m : ℕ} {M : Matrix (Fin m) (Fin m) K} (hM : ∀ i j : Fin m, j < i → M i j = 0)
    (hd : IsUnit M.det) :
    (∀ i j : Fin m, j < i → (M⁻¹) i j = 0) ∧ ∀ i, (M⁻¹) i i = (M i i)⁻¹ := by
  letI : Invertible M := Matrix.invertibleOfIsUnitDet M hd
  have h1 : M.BlockTriangular id := fun i j h => hM i j h
  have h2 := Matrix.blockTriangular_inv_of_blockTriangular h1
  have h3 : ∀ i j : Fin m, j < i → (M⁻¹) i j = 0 := fun i j h => h2 h
  refine ⟨h3, fun i => ?_⟩
  have := (ut_mul h3 hM).2 i
  rw [Matrix.nonsing_inv_mul _ hd, Matrix.one_apply_eq] at this
  exact eq_inv_of_mul_eq_one_left this.symm

end CFSG.LeanEval.Ore
