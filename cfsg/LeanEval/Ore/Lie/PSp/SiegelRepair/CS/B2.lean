module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Two-index symmetric perturbations

`B2 i j α β γ = α E_ii + β E_jj + γ (E_ij + E_ji)`; `det (1 + B2·C)` is a `2×2` determinant.
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix

variable {n : ℕ} {K : Type} [Field K]

/-- `[e_i e_j]` as an `n × 2` matrix -/
@[expose] def Pm2 (i j : Fin n) : Matrix (Fin n) (Fin 2) K :=
  Matrix.of fun r s => if s = 0 then (if r = i then 1 else 0) else (if r = j then 1 else 0)

/-- `α E_ii + β E_jj + γ (E_ij + E_ji)` -/
@[expose] def B2 (i j : Fin n) (α β γ : K) : Matrix (Fin n) (Fin n) K :=
  Pm2 i j * !![α, γ; γ, β] * (Pm2 i j)ᵀ

lemma B2_symm (i j : Fin n) (α β γ : K) : (B2 i j α β γ)ᵀ = B2 i j α β γ := by
  unfold B2
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  congr 2
  ext s t; fin_cases s <;> fin_cases t <;> simp

lemma B2_apply (i j : Fin n) (hij : i ≠ j) (α β γ : K) (r c : Fin n) :
    B2 i j α β γ r c =
      (if r = i then (if c = i then α else 0) + (if c = j then γ else 0) else 0) +
      (if r = j then (if c = i then γ else 0) + (if c = j then β else 0) else 0) := by
  unfold B2 Pm2
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.transpose_apply]
  simp
  split_ifs <;> simp_all


lemma B2_mul_apply (i j : Fin n) (hij : i ≠ j) (α β γ : K) (C : Matrix (Fin n) (Fin n) K) (r c : Fin n) :
    (B2 i j α β γ * C) r c =
      (if r = i then α * C i c + γ * C j c else 0) + (if r = j then γ * C i c + β * C j c else 0) := by
  simp only [Matrix.mul_apply, B2_apply i j hij]
  by_cases hri : r = i
  · have hrj : r ≠ j := fun h => hij (hri.symm.trans h)
    simp [hri, hrj, add_mul, Finset.sum_add_distrib, ite_mul, Finset.sum_ite_eq', hij, hij.symm]
  · by_cases hrj : r = j
    · simp [hri, hrj, add_mul, Finset.sum_add_distrib, ite_mul, Finset.sum_ite_eq', hij, hij.symm]
    · simp [hri, hrj]

lemma Pm2_gram (i j : Fin n) (C : Matrix (Fin n) (Fin n) K) :
    (Pm2 i j)ᵀ * C * Pm2 i j = !![C i i, C i j; C j i, C j j] := by
  ext s t
  fin_cases s <;> fin_cases t <;>
    simp [Pm2, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_ite_eq', Finset.sum_ite_eq]

lemma det_one_add_B2 (i j : Fin n) (α β γ : K) (C : Matrix (Fin n) (Fin n) K) :
    (1 + B2 i j α β γ * C).det =
      (1 + (α * C i i + γ * C j i)) * (1 + (γ * C i j + β * C j j)) -
        (α * C i j + γ * C j j) * (γ * C i i + β * C j i) := by
  have h : B2 i j α β γ * C = (Pm2 (K := K) i j * (!![α, γ; γ, β] : Matrix (Fin 2) (Fin 2) K)) * ((Pm2 (K := K) i j)ᵀ * C) := by
    unfold B2; simp only [Matrix.mul_assoc]
  rw [h, Matrix.det_one_add_mul_comm]
  have h2 : ((Pm2 (K := K) i j)ᵀ * C) * (Pm2 (K := K) i j * (!![α, γ; γ, β] : Matrix (Fin 2) (Fin 2) K)) =
      (!![C i i, C i j; C j i, C j j] : Matrix (Fin 2) (Fin 2) K) * !![α, γ; γ, β] := by
    rw [← Pm2_gram (K := K) i j C]
    simp only [Matrix.mul_assoc]
  rw [h2, Matrix.det_fin_two]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

end CFSG.LeanEval.Ore
