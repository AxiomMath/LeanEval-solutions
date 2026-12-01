module

public import LeanEval.Ore.Lie.PSp.SiegelRepair.CNegBig
public import Mathlib.Tactic.Module
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Preliminaries for `neg3_Rk1b`: facts about `A = u vᵀ - 1` in characteristic 3
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix

variable {n : ℕ} {K : Type} [Field K]

lemma K3_cases [Finite K] (hq : Nat.card K = 3) (x : K) : x = 0 ∨ x = 1 ∨ x = -1 := by
  classical
  haveI := Fintype.ofFinite K
  obtain ⟨h3, h2⟩ := three_zero_two_ne hq
  have hne : (-1 : K) ≠ 1 := fun h => h2 (by linear_combination -h)
  have hcard : ({0, 1, -1} : Finset K).card = 3 := by
    rw [Finset.card_eq_three]
    exact ⟨0, 1, -1, zero_ne_one, (neg_ne_zero.2 one_ne_zero).symm, hne.symm, rfl⟩
  have : ({0, 1, -1} : Finset K) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [hcard, Fintype.card_eq_nat_card, hq])
  have hx : x ∈ ({0, 1, -1} : Finset K) := by rw [this]; exact Finset.mem_univ x
  simpa using hx

lemma K3_sq [Finite K] (hq : Nat.card K = 3) (x : K) (hx : x ≠ 0) : x * x = 1 := by
  rcases K3_cases hq x with h | h | h
  · exact absurd h hx
  · rw [h]; ring
  · rw [h]; ring

lemma vmv_mul_vmv (u v u' v' : Fin n → K) :
    vecMulVec u v * vecMulVec u' v' = (v ⬝ᵥ u') • vecMulVec u v' := by
  ext i j
  simp [Matrix.mul_apply, vecMulVec_apply, dotProduct, Finset.sum_mul, Finset.mul_sum, mul_comm,
    mul_left_comm, mul_assoc]

lemma A_sq (u v : Fin n → K) (hvu : v ⬝ᵥ u = -1) (h3 : (3 : K) = 0) :
    (vecMulVec u v - 1 : Matrix (Fin n) (Fin n) K) * (vecMulVec u v - 1) = 1 := by
  rw [Matrix.sub_mul, Matrix.mul_sub, vmv_mul_vmv, hvu, Matrix.mul_one, Matrix.one_mul]
  have h : (-3 : K) = 0 := by linear_combination (-1 : K) * h3
  calc _ = (-3 : K) • vecMulVec u v + 1 := by module
    _ = 1 := by simp [h]

lemma det_A_vv (hn : n = 3) (u v : Fin n → K) (h3 : (3 : K) = 0)
    (hdet : (vecMulVec u v - 1 : Matrix (Fin n) (Fin n) K).det = 1) : v ⬝ᵥ u = -1 := by
  have e : (vecMulVec u v - 1 : Matrix (Fin n) (Fin n) K) = -(1 + vecMulVec (-u) v) := by
    ext i j; simp [vecMulVec_apply, Matrix.one_apply]; split_ifs <;> ring
  rw [e, Matrix.det_neg, vecMulVec_eq Unit, Matrix.det_one_add_replicateCol_mul_replicateRow,
    Fintype.card_fin] at hdet
  have hp : (-1 : K) ^ n = -1 := by rw [hn]; norm_num
  rw [hp] at hdet
  simp only [dotProduct_neg] at hdet
  have : v ⬝ᵥ u = 2 := by linear_combination hdet
  linear_combination this + h3

end CFSG.LeanEval.Ore
