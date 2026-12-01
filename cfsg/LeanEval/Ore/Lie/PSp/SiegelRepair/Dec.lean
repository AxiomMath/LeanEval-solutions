module

public import LeanEval.Ore.Lie.PSp.SiegelRepair.Defs

/-!
# Siegel decomposition of a symplectic matrix with invertible top-left block
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix PSpTorus

variable {n : ℕ} {K : Type} [Field K]

/-- the three block relations (columns) and (rows) of a symplectic matrix -/
lemma isSp_blocks {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K} (hM : IsSp M) :
    M.toBlocks₁₁ᵀ * M.toBlocks₂₁ = M.toBlocks₂₁ᵀ * M.toBlocks₁₁ ∧
    M.toBlocks₁₁ᵀ * M.toBlocks₂₂ - M.toBlocks₂₁ᵀ * M.toBlocks₁₂ = 1 ∧
    M.toBlocks₁₁ * M.toBlocks₁₂ᵀ = M.toBlocks₁₂ * M.toBlocks₁₁ᵀ ∧
    M.toBlocks₁₁ * M.toBlocks₂₂ᵀ - M.toBlocks₁₂ * M.toBlocks₂₁ᵀ = 1 := by
  obtain ⟨P, Q, R, S, rfl⟩ : ∃ P Q R S, M = fromBlocks P Q R S :=
    ⟨_, _, _, _, (fromBlocks_toBlocks M).symm⟩
  have hr : fromBlocks P Q R S * Jm n K * (fromBlocks P Q R S)ᵀ = Jm n K := by
    have h1 := hM.invertible
    have h2 := mul_eq_one_comm.1 h1
    have h3 : fromBlocks P Q R S * Jm n K * (fromBlocks P Q R S)ᵀ * Jm n K = -1 := by
      calc _ = -(fromBlocks P Q R S * (-(Jm n K * (fromBlocks P Q R S)ᵀ * Jm n K))) := by
              simp [Matrix.mul_assoc]
        _ = -1 := by rw [h2]
    have h4 := congrArg (· * Jm n K) h3
    simp only [Matrix.mul_assoc, Jm_mul_Jm, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul,
      Matrix.one_mul, neg_inj] at h4
    simpa [Matrix.mul_assoc] using h4
  have hc : (fromBlocks P Q R S)ᵀ * Jm n K * fromBlocks P Q R S = Jm n K := hM
  simp only [Jm, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.mul_zero,
    Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul, zero_add,
    add_zero] at hr hc
  have hr' := Matrix.fromBlocks_inj.1 hr
  have hc' := Matrix.fromBlocks_inj.1 hc
  simp only [Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
    Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (neg_add_eq_zero.1 hc'.1).symm
  · rw [← hc'.2.1]; abel
  · exact (neg_add_eq_zero.1 hr'.1).symm
  · rw [← hr'.2.1]; abel

/-- A symplectic matrix with invertible top-left block `P` is `low(C) · diag(P, P⁻ᵀ) · up(B)`. -/
lemma siegel_dec {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K} (hM : IsSp M)
    (hP : IsUnit M.toBlocks₁₁.det) :
    ∃ C B : Matrix (Fin n) (Fin n) K, Cᵀ = C ∧ Bᵀ = B ∧
      M = spLow C * fromBlocks M.toBlocks₁₁ 0 0 (M.toBlocks₁₁⁻¹)ᵀ * spUp B := by
  obtain ⟨h1, h2, h3, h4⟩ := isSp_blocks hM
  obtain ⟨P, Q, R, S, rfl⟩ : ∃ P Q R S, M = fromBlocks P Q R S :=
    ⟨_, _, _, _, (fromBlocks_toBlocks M).symm⟩
  simp only [Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
    Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂] at h1 h2 h3 h4 hP ⊢
  have i1 : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv _ hP
  have i2 : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul _ hP
  have t1 : (P⁻¹)ᵀ * Pᵀ = 1 := by rw [← Matrix.transpose_mul, i1, Matrix.transpose_one]
  have t2 : Pᵀ * (P⁻¹)ᵀ = 1 := by rw [← Matrix.transpose_mul, i2, Matrix.transpose_one]
  have hC : R * P⁻¹ = (P⁻¹)ᵀ * Rᵀ := by
    calc R * P⁻¹ = ((P⁻¹)ᵀ * Pᵀ) * R * P⁻¹ := by rw [t1, Matrix.one_mul]
      _ = (P⁻¹)ᵀ * (Pᵀ * R) * P⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (P⁻¹)ᵀ * (Rᵀ * P) * P⁻¹ := by rw [h1]
      _ = (P⁻¹)ᵀ * Rᵀ * (P * P⁻¹) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [i1, Matrix.mul_one]
  have hB : P⁻¹ * Q = Qᵀ * (P⁻¹)ᵀ := by
    calc P⁻¹ * Q = P⁻¹ * Q * (Pᵀ * (P⁻¹)ᵀ) := by rw [t2, Matrix.mul_one]
      _ = P⁻¹ * (Q * Pᵀ) * (P⁻¹)ᵀ := by simp only [Matrix.mul_assoc]
      _ = P⁻¹ * (P * Qᵀ) * (P⁻¹)ᵀ := by rw [h3]
      _ = (P⁻¹ * P) * Qᵀ * (P⁻¹)ᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [i2, Matrix.one_mul]
  have hS : S = R * P⁻¹ * Q + (P⁻¹)ᵀ := by
    have : Pᵀ * S = 1 + Rᵀ * Q := by rw [← h2]; abel
    calc S = ((P⁻¹)ᵀ * Pᵀ) * S := by rw [t1, Matrix.one_mul]
      _ = (P⁻¹)ᵀ * (Pᵀ * S) := by simp only [Matrix.mul_assoc]
      _ = (P⁻¹)ᵀ + (P⁻¹)ᵀ * Rᵀ * Q := by rw [this]; simp only [Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by rw [hC]; abel
  refine ⟨R * P⁻¹, P⁻¹ * Q, ?_, ?_, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hC, Matrix.transpose_nonsing_inv]
  · rw [Matrix.transpose_mul, ← hB]
  · simp only [spLow, spUp, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.mul_one, Matrix.one_mul, add_zero, zero_add]
    congr 1
    · rw [← Matrix.mul_assoc, i1, Matrix.one_mul]
    · rw [Matrix.mul_assoc R, i2, Matrix.mul_one]
    · simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P⁻¹ P, i2, Matrix.one_mul, hS]; simp only [Matrix.mul_assoc]

end CFSG.LeanEval.Ore
