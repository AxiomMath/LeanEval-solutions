module

public import LeanEval.Ore.Lie.PSU.RankGauss.SiegelDefs

/-!
# SU₆ Siegel cell: the objects `upperG`, `lowerG`, `levG` (S1)
-/

public section

namespace CFSG.LeanEval.Ore.SUn

open Matrix

variable {K : Type} [Field K]

/-- the `3 × 3` antidiagonal form -/
@[expose] def J3 : Matrix (Fin 3) (Fin 3) K := Jn 3

/-- Hermitian matrices -/
@[expose] def HermM (σ : K →+* K) (S : Matrix (Fin 3) (Fin 3) K) : Prop := adjN σ S = S

theorem J3_mul_self : (J3 : Matrix (Fin 3) (Fin 3) K) * J3 = 1 := Jn_mul_self

theorem adjN_J3 (σ : K →+* K) : adjN σ (J3 : Matrix (Fin 3) (Fin 3) K) = J3 := adjN_Jn σ

theorem adjN_adjN {n : ℕ} (σ : K →+* K) (hσσ : ∀ x, σ (σ x) = x) (M : Matrix (Fin n) (Fin n) K) :
    adjN σ (adjN σ M) = M := by
  ext i j; simp [adjN, hσσ]

theorem adjN_zero {n : ℕ} (σ : K →+* K) : adjN σ (0 : Matrix (Fin n) (Fin n) K) = 0 := by
  ext i j; simp [adjN]

theorem adjN_add {n : ℕ} (σ : K →+* K) (A B : Matrix (Fin n) (Fin n) K) :
    adjN σ (A + B) = adjN σ A + adjN σ B := by
  ext i j; simp [adjN]

theorem Jn6_eq : (Jn 6 : Matrix (Fin 6) (Fin 6) K) = blocks6 0 J3 J3 0 := by
  apply blocks6_ext
  · rw [blkA_blocks6]; ext i j
    simp only [blkA, Matrix.of_apply, Jn, Matrix.zero_apply, Fin.coe_castAdd]
    split_ifs <;> first | rfl | omega
  · rw [blkB_blocks6]; ext i j
    simp only [blkB, Matrix.of_apply, J3, Jn, Fin.coe_castAdd, Fin.coe_natAdd]
    split_ifs <;> first | rfl | omega
  · rw [blkC_blocks6]; ext i j
    simp only [blkC, Matrix.of_apply, J3, Jn, Fin.coe_castAdd, Fin.coe_natAdd]
    split_ifs <;> first | rfl | omega
  · rw [blkD_blocks6]; ext i j
    simp only [blkD, Matrix.of_apply, Jn, Matrix.zero_apply, Fin.coe_natAdd]
    split_ifs <;> first | rfl | omega

variable [CharP K 2]

theorem mat_add_self {n : ℕ} (M : Matrix (Fin n) (Fin n) K) : M + M = 0 := by
  rw [← two_smul K M, CharTwo.two_eq_zero, zero_smul]

/-- `[[1, J3 S], [0, 1]]` -/
@[expose] def upperG (S : Matrix (Fin 3) (Fin 3) K) : GL (Fin 6) K where
  val := blocks6 1 (J3 * S) 0 1
  inv := blocks6 1 (J3 * S) 0 1
  val_inv := by
    rw [blocks6_mul, ← blocks6_one]
    congr 1 <;> simp [mat_add_self]
  inv_val := by
    rw [blocks6_mul, ← blocks6_one]
    congr 1 <;> simp [mat_add_self]

/-- `[[1, 0], [J3 S, 1]]` -/
@[expose] def lowerG (S : Matrix (Fin 3) (Fin 3) K) : GL (Fin 6) K where
  val := blocks6 1 0 (J3 * S) 1
  inv := blocks6 1 0 (J3 * S) 1
  val_inv := by
    rw [blocks6_mul, ← blocks6_one]
    congr 1 <;> simp [mat_add_self]
  inv_val := by
    rw [blocks6_mul, ← blocks6_one]
    congr 1 <;> simp [mat_add_self]

theorem upperG_coe (S : Matrix (Fin 3) (Fin 3) K) :
    ((upperG S : GL (Fin 6) K) : Matrix (Fin 6) (Fin 6) K) = blocks6 1 (J3 * S) 0 1 := rfl
theorem lowerG_coe (S : Matrix (Fin 3) (Fin 3) K) :
    ((lowerG S : GL (Fin 6) K) : Matrix (Fin 6) (Fin 6) K) = blocks6 1 0 (J3 * S) 1 := rfl

variable (σ : K →+* K)

/-- Levi element `diag(M, J3 (M^*)⁻¹ J3)` -/
@[expose] def levG (M : GL (Fin 3) K) : GL (Fin 6) K where
  val := blocks6 (M : Matrix (Fin 3) (Fin 3) K) 0 0
    (J3 * adjN σ ((M⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) * J3)
  inv := blocks6 ((M⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) 0 0
    (J3 * adjN σ (M : Matrix (Fin 3) (Fin 3) K) * J3)
  val_inv := by
    rw [blocks6_mul, ← blocks6_one]
    have h1 : (M : Matrix (Fin 3) (Fin 3) K) * ((M⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) = 1 := by
      rw [← Units.val_mul]; simp
    have h2 : J3 * adjN σ ((M⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) * J3 *
        (J3 * adjN σ (M : Matrix (Fin 3) (Fin 3) K) * J3) = 1 := by
      calc _ = J3 * (adjN σ ((M⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) *
            (J3 * J3) * adjN σ (M : Matrix (Fin 3) (Fin 3) K)) * J3 := by simp only [Matrix.mul_assoc]
        _ = 1 := by
          rw [J3_mul_self, Matrix.mul_one, ← adjN_mul]
          have : ((M : Matrix (Fin 3) (Fin 3) K)) * ((M⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) = 1 := h1
          rw [this, adjN_one, Matrix.mul_one, J3_mul_self]
    congr 1 <;> simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, h1, h2]
  inv_val := by
    rw [blocks6_mul, ← blocks6_one]
    have h1 : ((M⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) * (M : Matrix (Fin 3) (Fin 3) K) = 1 := by
      rw [← Units.val_mul]; simp
    have h2 : J3 * adjN σ (M : Matrix (Fin 3) (Fin 3) K) * J3 *
        (J3 * adjN σ ((M⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) * J3) = 1 := by
      calc _ = J3 * (adjN σ (M : Matrix (Fin 3) (Fin 3) K) *
            (J3 * J3) * adjN σ ((M⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K)) * J3 := by
              simp only [Matrix.mul_assoc]
        _ = 1 := by
          rw [J3_mul_self, Matrix.mul_one, ← adjN_mul, h1, adjN_one, Matrix.mul_one, J3_mul_self]
    congr 1 <;> simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, h1, h2]

theorem levG_coe (M : GL (Fin 3) K) :
    ((levG σ M : GL (Fin 6) K) : Matrix (Fin 6) (Fin 6) K) = blocks6 (M : Matrix (Fin 3) (Fin 3) K) 0 0
      (J3 * adjN σ ((M⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) * J3) := rfl

end CFSG.LeanEval.Ore.SUn
