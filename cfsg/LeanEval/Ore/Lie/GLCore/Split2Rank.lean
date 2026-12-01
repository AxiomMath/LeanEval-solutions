module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.GroupTheory.OrderOfElement

/-!
# split_two: rank certificate for the Schur complement

* `s2_schur_inv`: `S * (Z Ai Y) = 1` (pure algebra from the biorthogonal identities).
* `rank_ge_two_of_vecs`: over `𝔽₂`, three nonzero images `Q z₁, Q z₂, Q (z₁+z₂)` force `rank Q ≥ 2`.
* `schur_rank_ge_two`: certificate ⇒ `2 ≤ rank (S - 1)`.
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix

variable {K : Type*} [Field K]

theorem s2_schur_inv {n : ℕ} (A Ai : Matrix (Fin (3 + n)) (Fin (3 + n)) K) (hA : A * Ai = 1)
    (Xm : Matrix (Fin (3 + n)) (Fin 3) K) (Lm : Matrix (Fin 3) (Fin (3 + n)) K)
    (Y : Matrix (Fin (3 + n)) (Fin n) K) (Z : Matrix (Fin n) (Fin (3 + n)) K)
    (h1 : Lm * Xm = 1) (h2 : Lm * (A - 1) * Xm = 0) (hY : Lm * Y = 0) (hZ : Z * Y = 1)
    (hYZ : Y * Z + Xm * Lm = 1) :
    (Z * A * Y - (Z * A * Xm) * (Lm * A * Y)) * (Z * Ai * Y) = 1 := by
  have hAX : Lm * A * Xm = 1 := by
    have : Lm * (A - 1) * Xm = Lm * A * Xm - Lm * Xm := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    rw [this, h1] at h2
    exact sub_eq_zero.mp h2
  -- E1 : Z Y = Z A (Y Z + Xm Lm) Ai Y
  have E1 : (1 : Matrix (Fin n) (Fin n) K) =
      (Z * A * Y) * (Z * Ai * Y) + (Z * A * Xm) * (Lm * Ai * Y) := by
    calc (1 : Matrix (Fin n) (Fin n) K) = Z * Y := hZ.symm
      _ = Z * (A * Ai) * Y := by rw [hA, Matrix.mul_one]
      _ = Z * A * (Y * Z + Xm * Lm) * Ai * Y := by rw [hYZ]; simp [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  have E2 : (0 : Matrix (Fin 3) (Fin n) K) =
      (Lm * A * Y) * (Z * Ai * Y) + (Lm * Ai * Y) := by
    calc (0 : Matrix (Fin 3) (Fin n) K) = Lm * Y := hY.symm
      _ = Lm * (A * Ai) * Y := by rw [hA, Matrix.mul_one]
      _ = Lm * A * (Y * Z + Xm * Lm) * Ai * Y := by rw [hYZ]; simp [Matrix.mul_assoc]
      _ = (Lm * A * Y) * (Z * Ai * Y) + (Lm * A * Xm) * (Lm * Ai * Y) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = _ := by rw [hAX, Matrix.one_mul]
  have E3 : Lm * Ai * Y = -((Lm * A * Y) * (Z * Ai * Y)) :=
    eq_neg_of_add_eq_zero_right E2.symm
  rw [E3] at E1
  rw [Matrix.sub_mul, Matrix.mul_neg] at *
  simp only [Matrix.mul_assoc, Matrix.mul_neg] at E1 ⊢
  rw [sub_eq_add_neg]
  exact E1.symm


theorem rank_ge_two_of_vecs [Finite K] (hK : Nat.card K = 2) {n : ℕ} (Q : Matrix (Fin n) (Fin n) K)
    (z1 z2 : Fin n → K) (h1 : Q *ᵥ z1 ≠ 0) (h2 : Q *ᵥ z2 ≠ 0) (h3 : Q *ᵥ (z1 + z2) ≠ 0) :
    2 ≤ Q.rank := by
  classical
  haveI := Fintype.ofFinite K
  by_contra hlt
  push Not at hlt
  have hle : Module.finrank K (LinearMap.range Q.mulVecLin) ≤ 1 := by
    have := hlt; unfold Matrix.rank at this; omega
  have hcard : Fintype.card (LinearMap.range Q.mulVecLin) ≤ 2 := by
    rw [Module.card_eq_pow_finrank (K := K) (V := LinearMap.range Q.mulVecLin)]
    have hKc : Fintype.card K = 2 := by rw [← Nat.card_eq_fintype_card]; exact hK
    rw [hKc]
    calc 2 ^ Module.finrank K (LinearMap.range Q.mulVecLin) ≤ 2 ^ 1 :=
          Nat.pow_le_pow_right (by norm_num) hle
      _ = 2 := by norm_num
  let a : LinearMap.range Q.mulVecLin := ⟨Q *ᵥ z1, ⟨z1, rfl⟩⟩
  let b : LinearMap.range Q.mulVecLin := ⟨Q *ᵥ z2, ⟨z2, rfl⟩⟩
  have hab : a ≠ b := by
    intro h
    apply h3
    have : Q *ᵥ z1 = Q *ᵥ z2 := congrArg Subtype.val h
    rw [Matrix.mulVec_add, this]
    have h2K : (2 : K) = 0 := by
      have := Nat.cast_card_eq_zero K
      rwa [← Nat.card_eq_fintype_card, hK, Nat.cast_ofNat] at this
    rw [← two_smul K (Q *ᵥ z2), h2K, zero_smul]
  have ha0 : a ≠ 0 := fun h => h1 (congrArg Subtype.val h)
  have hb0 : b ≠ 0 := fun h => h2 (congrArg Subtype.val h)
  have : 3 ≤ Fintype.card (LinearMap.range Q.mulVecLin) := by
    have hs : ({0, a, b} : Finset (LinearMap.range Q.mulVecLin)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hab]
      simp [ha0.symm, hb0.symm]
    calc 3 = _ := hs.symm
      _ ≤ _ := Finset.card_le_univ _
  omega


theorem schur_rank_ge_two [Finite K] (hK : Nat.card K = 2) {n : ℕ}
    (A Ai : Matrix (Fin (3 + n)) (Fin (3 + n)) K) (hA : A * Ai = 1)
    (Xm : Matrix (Fin (3 + n)) (Fin 3) K) (Lm : Matrix (Fin 3) (Fin (3 + n)) K)
    (Y : Matrix (Fin (3 + n)) (Fin n) K) (Z : Matrix (Fin n) (Fin (3 + n)) K)
    (h1 : Lm * Xm = 1) (h2 : Lm * (A - 1) * Xm = 0) (hY : Lm * Y = 0) (hZ : Z * Y = 1)
    (hYZ : Y * Z + Xm * Lm = 1) (z1 z2 : Fin n → K)
    (hz1 : (Z * (Ai - 1) * Y) *ᵥ z1 ≠ 0) (hz2 : (Z * (Ai - 1) * Y) *ᵥ z2 ≠ 0)
    (hz3 : (Z * (Ai - 1) * Y) *ᵥ (z1 + z2) ≠ 0) :
    2 ≤ (Z * A * Y - (Z * A * Xm) * (Lm * A * Y) - 1).rank := by
  set S := Z * A * Y - (Z * A * Xm) * (Lm * A * Y) with hS
  set W := Z * Ai * Y with hW
  have hSW : S * W = 1 := s2_schur_inv A Ai hA Xm Lm Y Z h1 h2 hY hZ hYZ
  have hWS : W * S = 1 := mul_eq_one_comm.mp hSW
  have hQ : Z * (Ai - 1) * Y = (-W) * (S - 1) := by
    rw [Matrix.neg_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hZ, Matrix.mul_sub, hWS, Matrix.mul_one]
    simp [hW]
  have := rank_ge_two_of_vecs hK (Z * (Ai - 1) * Y) z1 z2 hz1 hz2 hz3
  rw [hQ] at this
  exact le_trans this (Matrix.rank_mul_le_right _ _)

end CFSG.LeanEval.Ore.GLCore
