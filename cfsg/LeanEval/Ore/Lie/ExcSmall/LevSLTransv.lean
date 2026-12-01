module

public import LeanEval.Ore.Lie.ExcSmall.LevSLReg
public import Mathlib.LinearAlgebra.Matrix.Block
public import LeanEval.Ore.Lie.PSL.SmallField.Ge4.TransvComm

/-!
# A transvection is a product of two regular unipotents (`|K| ≥ 3`)

Core: `1 + y ⊗ e₀` with `y 0 = 0` is a product of two regular unit lower triangular matrices.
-/

public section

namespace CFSG.LeanEval.Ore.ExcSmall

open Matrix CFSG.LeanEval.Ore

variable {K : Type} [Field K] {m : ℕ}

/-- inverse of a unit lower triangular matrix is unit lower triangular -/
theorem inv_lower {B : Matrix (Fin m) (Fin m) K} (h1 : ∀ i j : Fin m, i.val < j.val → B i j = 0)
    (h2 : ∀ i, B i i = 1) :
    (∀ i j : Fin m, i.val < j.val → B⁻¹ i j = 0) ∧ (∀ i, B⁻¹ i i = 1) ∧ B⁻¹ * B = 1 := by
  have hdet : B.det = 1 := by
    have : B.BlockTriangular (fun i => OrderDual.toDual i) := fun i j hij => h1 i j hij
    rw [Matrix.det_of_lowerTriangular B h1]
    simp [h2]
  have hu : IsUnit B.det := by rw [hdet]; exact isUnit_one
  have hinv : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
  haveI : Invertible B := Matrix.invertibleOfIsUnitDet B hu
  have hb : B.BlockTriangular (fun i => OrderDual.toDual i) := fun i j hij => h1 i j hij
  have hbi := Matrix.blockTriangular_inv_of_blockTriangular hb
  have hlow : ∀ i j : Fin m, i.val < j.val → B⁻¹ i j = 0 := fun i j hij => by
    have := hbi (show OrderDual.toDual j < OrderDual.toDual i from hij)
    simpa [Matrix.invOf_eq_nonsing_inv] using this
  refine ⟨hlow, fun i => ?_, Matrix.nonsing_inv_mul _ hu⟩
  have := congrFun (congrFun hinv i) i
  rw [Matrix.mul_apply, Finset.sum_eq_single i] at this
  · simpa [h2] using this
  · intro k _ hk
    rcases lt_or_gt_of_ne (show k.val ≠ i.val from fun e => hk (Fin.ext e)) with hlt | hgt
    · rw [hlow k i hlt, mul_zero]
    · rw [h1 i k hgt, zero_mul]
  · simp

theorem lower_factor (y : Fin (m + 2) → K) (hy : y 0 = 0) (d : K) (hd : d ≠ 0) (hdy : d ≠ y 1) :
    ∃ B C : Matrix (Fin (m + 2)) (Fin (m + 2)) K, IsRegUnip B ∧ IsRegUnip C ∧
      1 + vecMulVec y (Pi.single 0 1) = B * C := by
  let D : Matrix (Fin (m + 2)) (Fin (m + 2)) K :=
    Matrix.of fun i j => if i.val = j.val + 1 then (if j.val = 0 then d else 1) else 0
  let M : Matrix (Fin (m + 2)) (Fin (m + 2)) K :=
    vecMulVec y (Pi.single 0 1) - D
  have hD1 : ∀ i j : Fin (m + 2), i.val ≤ j.val → D i j = 0 := fun i j h => by
    simp only [D, Matrix.of_apply]; rw [if_neg (by omega)]
  have hM1 : ∀ i j : Fin (m + 2), i.val ≤ j.val → M i j = 0 := fun i j h => by
    simp only [M, Matrix.sub_apply, hD1 i j h, vecMulVec_apply, Pi.single_apply, sub_zero]
    by_cases hj : j = 0
    · subst hj
      have : i = 0 := Fin.ext (by have h0 : (0 : Fin (m + 2)).val = 0 := rfl; omega)
      subst this; simp [hy]
    · simp [hj]
  have hM2 : ∀ i j : Fin (m + 2), i.val = j.val + 1 → M i j ≠ 0 := fun i j h => by
    simp only [M, Matrix.sub_apply, D, Matrix.of_apply, vecMulVec_apply, Pi.single_apply, h,
      if_true]
    by_cases hj : j = 0
    · subst hj
      have hi : i = 1 := Fin.ext (by
        have h0 : (0 : Fin (m + 2)).val = 0 := rfl
        have h1 : (1 : Fin (m + 2)).val = 1 := by simp
        omega)
      subst hi
      simp only [Fin.val_zero, if_true, mul_one]
      exact sub_ne_zero.2 (Ne.symm hdy)
    · have : j.val ≠ 0 := fun e => hj (Fin.ext (by simpa using e))
      simp [hj, this]
  have hB : RegUnitLower (D + 1) := by
    refine ⟨fun i j hij => ?_, fun i => ?_, fun i j hij => ?_⟩
    · simp [hD1 i j hij.le, Matrix.one_apply_ne (Fin.ne_of_lt hij)]
    · simp [hD1 i i le_rfl]
    · have hne : i ≠ j := by intro e; subst e; omega
      simp only [Matrix.add_apply, D, Matrix.of_apply, Matrix.one_apply_ne hne, add_zero]
      have hij' : i.val = j.val + 1 := hij.symm
      by_cases hj : j.val = 0 <;> simp [hij', hj, hd]
  obtain ⟨hi1, hi2, hi3⟩ := inv_lower (B := D + 1) hB.1 hB.2.1
  let N : Matrix (Fin (m + 2)) (Fin (m + 2)) K := (D + 1)⁻¹ * M
  have hN1 : ∀ i j : Fin (m + 2), i.val ≤ j.val → N i j = 0 := fun i j h => by
    simp only [N, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro l _
    by_cases hl : i.val < l.val
    · rw [hi1 i l hl, zero_mul]
    · rw [hM1 l j (by omega), mul_zero]
  have hN2 : ∀ i j : Fin (m + 2), i.val = j.val + 1 → N i j ≠ 0 := fun i j h => by
    simp only [N, Matrix.mul_apply]
    rw [Finset.sum_eq_single i]
    · rw [hi2, one_mul]; exact hM2 i j h
    · intro l _ hl
      rcases lt_or_gt_of_ne (show l.val ≠ i.val from fun e => hl (Fin.ext e)) with hlt | hgt
      · rw [hM1 l j (by omega), mul_zero]
      · rw [hi1 i l hgt, zero_mul]
    · simp
  refine ⟨D + 1, N + 1, isRegUnip_of_regLower hB, isRegUnip_of_lower_ne N hN1 hN2, ?_⟩
  have : (D + 1) * (N + 1) = (D + 1) * N + (D + 1) := by rw [mul_add, mul_one]
  have hDN : (D + 1) * N = M := by
    simp only [N]
    rw [← mul_assoc]
    have h' : (D + 1) * (D + 1)⁻¹ = 1 := by
      rw [Matrix.mul_nonsing_inv]
      have hdet : (D + 1).det = 1 := by
        rw [Matrix.det_of_lowerTriangular _ hB.1]; simp [hB.2.1]
      rw [hdet]; exact isUnit_one
    rw [h', one_mul]
  rw [this, hDN]
  simp only [M]; abel

theorem exists_ne_two {K : Type} [Field K] [Finite K] (h3 : 3 ≤ Nat.card K) (a : K) :
    ∃ d : K, d ≠ 0 ∧ d ≠ a := by
  classical
  have := Fintype.ofFinite K
  by_contra hcon
  push Not at hcon
  have hsub : (Finset.univ : Finset K) ⊆ {0, a} := fun d _ => by
    by_cases h0 : d = 0
    · simp [h0]
    · simp [hcon d h0]
  have h1 := Finset.card_le_card hsub
  have h2 : ({0, a} : Finset K).card ≤ 2 := Finset.card_le_two
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at h1
  omega

theorem transv_factor [Finite K] (h3 : 3 ≤ Nat.card K) (v w : Fin (m + 2) → K) (hw : w ≠ 0)
    (hwv : w ⬝ᵥ v = 0) :
    ∃ B C : Matrix (Fin (m + 2)) (Fin (m + 2)) K, IsRegUnip B ∧ IsRegUnip C ∧
      1 + vecMulVec v w = B * C := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
    by_contra h; push Not at h; exact hw (funext h)
  set e : Fin (m + 2) → K := Pi.single j 1 with he
  set R : Matrix (Fin (m + 2)) (Fin (m + 2)) K := 1 + vecMulVec e (w - e) with hR
  have hdet : R.det = w j := by
    rw [hR, det_one_add_vecMulVec]
    simp [he, sub_dotProduct, dotProduct_single]
  have hu : IsUnit R.det := by rw [hdet]; exact isUnit_iff_ne_zero.2 hj
  have hRRi : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
  have hRiR : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul _ hu
  have hwR : e ᵥ* R = w := by
    rw [hR, Matrix.vecMul_add, Matrix.vecMul_one, Matrix.vecMul_vecMulVec]
    have : e ⬝ᵥ e = 1 := by simp [he, dotProduct_single]
    rw [this, one_smul]; abel
  have hwRi : w ᵥ* R⁻¹ = e := by
    rw [← hwR, Matrix.vecMul_vecMul, hRRi, Matrix.vecMul_one]
  set σ : Equiv.Perm (Fin (m + 2)) := Equiv.swap 0 j with hσ
  set P : Matrix (Fin (m + 2)) (Fin (m + 2)) K := R⁻¹.submatrix id σ with hP
  set Q : Matrix (Fin (m + 2)) (Fin (m + 2)) K := R.submatrix σ id with hQ
  have h1 : P * Q = 1 := by
    rw [hP, hQ, Matrix.submatrix_mul_equiv, hRiR]; simp
  have h2 : Q * P = 1 := by
    exact mul_eq_one_comm.1 h1
  have hwP : w ᵥ* P = Pi.single 0 1 := by
    ext a
    have : (w ᵥ* P) a = (w ᵥ* R⁻¹) (σ a) := by
      simp [hP, Matrix.vecMul, dotProduct, Matrix.submatrix_apply]
    rw [this, hwRi, he]
    simp only [Pi.single_apply]
    have : (σ a = j) ↔ (a = 0) := by
      rw [hσ, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
    simp only [this]
  have hy0 : (Q *ᵥ v) 0 = 0 := by
    have : (Pi.single 0 1 : Fin (m + 2) → K) ⬝ᵥ (Q *ᵥ v) = w ⬝ᵥ v := by
      rw [← hwP, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, h1, Matrix.vecMul_one]
    rw [single_dotProduct, one_mul] at this
    rw [this, hwv]
  have hconj : Q * (1 + vecMulVec v w) * P = 1 + vecMulVec (Q *ᵥ v) (Pi.single 0 1) := by
    rw [mul_add, add_mul, mul_one, h2, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, hwP]
  obtain ⟨d, hd0, hdy⟩ := exists_ne_two h3 ((Q *ᵥ v) 1)
  obtain ⟨B', C', hB', hC', hBC⟩ := lower_factor (Q *ᵥ v) hy0 d hd0 hdy
  refine ⟨P * B' * Q, P * C' * Q, F2.isRegUnip_conj P Q h1 h2 hB', F2.isRegUnip_conj P Q h1 h2 hC', ?_⟩
  have : P * B' * Q * (P * C' * Q) = P * (B' * C') * Q := by
    calc P * B' * Q * (P * C' * Q) = P * B' * (Q * P) * C' * Q := by simp only [mul_assoc]
      _ = P * (B' * C') * Q := by rw [h2, mul_one]; simp only [mul_assoc]
  rw [this, ← hBC, ← hconj]
  calc 1 + vecMulVec v w = (P * Q) * (1 + vecMulVec v w) * (P * Q) := by rw [h1, one_mul, mul_one]
    _ = P * (Q * (1 + vecMulVec v w) * P) * Q := by simp only [mul_assoc]

end CFSG.LeanEval.Ore.ExcSmall
