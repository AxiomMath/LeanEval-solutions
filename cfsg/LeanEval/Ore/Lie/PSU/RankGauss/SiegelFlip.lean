module

public import LeanEval.Ore.Lie.PSU.RankGauss.SiegelCell
public import LeanEval.Ore.Lie.PSU.RankGauss.SiegelAlg

/-!
# SU₆ Siegel cell: the det flip (S3)

Conjugation by `upperG T` (resp. `lowerG T`) changes the Levi block `blkA` by `J3 T blkC`
(resp. `blkB J3 T`).
-/

public section

namespace CFSG.LeanEval.Ore.SUn

open Matrix

variable {K : Type} [Field K] [CharP K 2] (σ : K →+* K)

theorem upperG_sq (T : Matrix (Fin 3) (Fin 3) K) : upperG T * upperG T = 1 := by
  apply Units.ext
  rw [Units.val_mul, upperG_coe, blocks6_mul, Units.val_one, ← blocks6_one]
  congr 1 <;> simp [mat_add_self]

theorem lowerG_sq (T : Matrix (Fin 3) (Fin 3) K) : lowerG T * lowerG T = 1 := by
  apply Units.ext
  rw [Units.val_mul, lowerG_coe, blocks6_mul, Units.val_one, ← blocks6_one]
  congr 1 <;> simp [mat_add_self]

theorem upperG_inv (T : Matrix (Fin 3) (Fin 3) K) : (upperG T)⁻¹ = upperG T :=
  inv_eq_of_mul_eq_one_right (upperG_sq T)

theorem lowerG_inv (T : Matrix (Fin 3) (Fin 3) K) : (lowerG T)⁻¹ = lowerG T :=
  inv_eq_of_mul_eq_one_right (lowerG_sq T)

theorem blkA_upper_conj (T : Matrix (Fin 3) (Fin 3) K) (A : GL (Fin 6) K) :
    blkA ((upperG T * A * (upperG T)⁻¹ : GL (Fin 6) K) : Matrix (Fin 6) (Fin 6) K) =
      blkA (A : Matrix (Fin 6) (Fin 6) K) + J3 * T * blkC (A : Matrix (Fin 6) (Fin 6) K) := by
  rw [upperG_inv]
  simp only [Units.val_mul, upperG_coe, blkA_mul, blkB_mul, blkC_mul, blkD_mul, blkA_blocks6,
    blkB_blocks6, blkC_blocks6, blkD_blocks6]
  simp [Matrix.mul_assoc, Matrix.add_mul]

theorem blkC_upper_conj (T : Matrix (Fin 3) (Fin 3) K) (A : GL (Fin 6) K) :
    blkC ((upperG T * A * (upperG T)⁻¹ : GL (Fin 6) K) : Matrix (Fin 6) (Fin 6) K) =
      blkC (A : Matrix (Fin 6) (Fin 6) K) := by
  rw [upperG_inv]
  simp only [Units.val_mul, upperG_coe, blkA_mul, blkB_mul, blkC_mul, blkD_mul, blkA_blocks6,
    blkB_blocks6, blkC_blocks6, blkD_blocks6]
  simp

theorem blkA_lower_conj (T : Matrix (Fin 3) (Fin 3) K) (A : GL (Fin 6) K) :
    blkA ((lowerG T * A * (lowerG T)⁻¹ : GL (Fin 6) K) : Matrix (Fin 6) (Fin 6) K) =
      blkA (A : Matrix (Fin 6) (Fin 6) K) + blkB (A : Matrix (Fin 6) (Fin 6) K) * (J3 * T) := by
  rw [lowerG_inv]
  simp only [Units.val_mul, lowerG_coe, blkA_mul, blkB_mul, blkC_mul, blkD_mul, blkA_blocks6,
    blkB_blocks6, blkC_blocks6, blkD_blocks6]
  simp [Matrix.mul_assoc, Matrix.add_mul]

theorem blkB_lower_conj (T : Matrix (Fin 3) (Fin 3) K) (A : GL (Fin 6) K) :
    blkB ((lowerG T * A * (lowerG T)⁻¹ : GL (Fin 6) K) : Matrix (Fin 6) (Fin 6) K) =
      blkB (A : Matrix (Fin 6) (Fin 6) K) := by
  rw [lowerG_inv]
  simp only [Units.val_mul, lowerG_coe, blkA_mul, blkB_mul, blkC_mul, blkD_mul, blkA_blocks6,
    blkB_blocks6, blkC_blocks6, blkD_blocks6]
  simp

variable {σ}

theorem herm_J3_conj (hσσ : ∀ x, σ (σ x) = x) {T : Matrix (Fin 3) (Fin 3) K} (hT : HermM σ T) :
    HermM σ (J3 * T * J3) := by
  unfold HermM at *
  rw [adjN_mul, adjN_mul, adjN_J3, hT, Matrix.mul_assoc]

/-- Upper flip: conjugating by `upperG (J3 T' J3)` replaces `blkA` by `(1 + T' S₁) blkA`. -/
theorem upper_flip (hσσ : ∀ x, σ (σ x) = x) {A : GL (Fin 6) K} (hA : A ∈ Un σ 6)
    (ha : IsUnit (blkA (A : Matrix (Fin 6) (Fin 6) K))) :
    ∃ S₁ : Matrix (Fin 3) (Fin 3) K, HermM σ S₁ ∧
      blkC (A : Matrix (Fin 6) (Fin 6) K) = J3 * S₁ * blkA (A : Matrix (Fin 6) (Fin 6) K) ∧
      ∀ T' : Matrix (Fin 3) (Fin 3) K, HermM σ T' →
        (upperG (J3 * T' * J3) * A * (upperG (J3 * T' * J3))⁻¹ ∈ Un σ 6) ∧
        blkA ((upperG (J3 * T' * J3) * A * (upperG (J3 * T' * J3))⁻¹ : GL (Fin 6) K) :
            Matrix (Fin 6) (Fin 6) K) = (1 + T' * S₁) * blkA (A : Matrix (Fin 6) (Fin 6) K) ∧
        blkC ((upperG (J3 * T' * J3) * A * (upperG (J3 * T' * J3))⁻¹ : GL (Fin 6) K) :
            Matrix (Fin 6) (Fin 6) K) = blkC (A : Matrix (Fin 6) (Fin 6) K) := by
  obtain ⟨S₁, S₂, h₁, h₂, -, hC, -⟩ := cell_of_blockinv σ hA ha
  refine ⟨S₁, h₁, hC, fun T' hT' => ?_⟩
  have hH := herm_J3_conj hσσ hT'
  refine ⟨?_, ?_, blkC_upper_conj _ _⟩
  · exact (Un σ 6).mul_mem ((Un σ 6).mul_mem (upperG_mem_Un σ hH) hA) ((Un σ 6).inv_mem (upperG_mem_Un σ hH))
  · rw [blkA_upper_conj, hC]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc J3 J3, J3_mul_self, Matrix.one_mul,
      Matrix.add_mul, Matrix.one_mul]

/-- Lower flip: conjugating by `lowerG T'` replaces `blkA` by `blkA (1 + S₂' T')`, `S₂' = J3 S₂ J3`. -/
theorem lower_flip (hσσ : ∀ x, σ (σ x) = x) {A : GL (Fin 6) K} (hA : A ∈ Un σ 6)
    (ha : IsUnit (blkA (A : Matrix (Fin 6) (Fin 6) K))) :
    ∃ S₂ : Matrix (Fin 3) (Fin 3) K, HermM σ S₂ ∧
      blkB (A : Matrix (Fin 6) (Fin 6) K) = blkA (A : Matrix (Fin 6) (Fin 6) K) * (J3 * S₂) ∧
      ∀ T' : Matrix (Fin 3) (Fin 3) K, HermM σ T' →
        (lowerG T' * A * (lowerG T')⁻¹ ∈ Un σ 6) ∧
        blkA ((lowerG T' * A * (lowerG T')⁻¹ : GL (Fin 6) K) : Matrix (Fin 6) (Fin 6) K) =
          blkA (A : Matrix (Fin 6) (Fin 6) K) * (1 + (J3 * S₂ * J3) * T') ∧
        blkB ((lowerG T' * A * (lowerG T')⁻¹ : GL (Fin 6) K) : Matrix (Fin 6) (Fin 6) K) =
          blkB (A : Matrix (Fin 6) (Fin 6) K) := by
  obtain ⟨S₁, S₂, h₁, h₂, -, -, hB⟩ := cell_of_blockinv σ hA ha
  refine ⟨S₂, h₂, hB, fun T' hT' => ?_⟩
  refine ⟨?_, ?_, blkB_lower_conj _ _⟩
  · exact (Un σ 6).mul_mem ((Un σ 6).mul_mem (lowerG_mem_Un σ hT') hA) ((Un σ 6).inv_mem (lowerG_mem_Un σ hT'))
  · rw [blkA_lower_conj, hB]
    simp [Matrix.mul_add, Matrix.mul_assoc]

end CFSG.LeanEval.Ore.SUn
