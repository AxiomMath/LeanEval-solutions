module

public import LeanEval.Ore.Lie.GLCore.BlockPoly
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.RingTheory.AdjoinRoot

/-!
# Auxiliary lemmas for the φ-peel step
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix Polynomial

variable {K : Type*} [Field K]

/-- A monic polynomial is the characteristic polynomial of a matrix indexed by `Fin (natDegree)`. -/
theorem exists_matrix_charpoly {φ : K[X]} (hm : φ.Monic) :
    ∃ X : Matrix (Fin φ.natDegree) (Fin φ.natDegree) K, X.charpoly = φ := by
  have hne : φ ≠ 0 := hm.ne_zero
  let pb := AdjoinRoot.powerBasis hne
  have hd : pb.dim = φ.natDegree := AdjoinRoot.powerBasis_dim hne
  have h1 : (Algebra.leftMulMatrix pb.basis pb.gen).charpoly = φ := by
    rw [charpoly_leftMulMatrix, AdjoinRoot.powerBasis_gen, AdjoinRoot.minpoly_root hne, hm.leadingCoeff]
    simp
  refine ⟨Matrix.reindex (finCongr hd) (finCongr hd) (Algebra.leftMulMatrix pb.basis pb.gen), ?_⟩
  rw [Matrix.charpoly_reindex, h1]


variable {m ι : Type*} [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]

theorem isUnit_det_of_charpoly {φ : K[X]} (h0 : φ.coeff 0 ≠ 0) (X : Matrix m m K)
    (hX : X.charpoly = φ) : IsUnit X.det := by
  rw [Matrix.det_eq_sign_charpoly_coeff, hX, isUnit_iff_ne_zero]
  simp [h0]

/-- Assembly of the φ-peel factorisation from the blocks. -/
theorem phiFact_of_blocks {φ F : K[X]} (h0 : φ.coeff 0 ≠ 0) (X : Matrix m m K)
    (hX : X.charpoly = φ) (A12 : Matrix m ι K) (A21 : Matrix ι m K) (B' E' : Matrix ι ι K)
    (hE' : IsUnit E'.det)
    (hCB : IsCyc (fromBlocks X 0 (A21 * X) B') F)
    (hCE : IsCyc (fromBlocks X (-(A12 * E'⁻¹)) 0 E'⁻¹) F)
    (c0 r0 : m ⊕ ι → K) (hc0 : (fun i => c0 (Sum.inl i)) ≠ 0)
    (hr0 : (fun i => r0 (Sum.inl i)) ≠ 0) :
    PhiFact φ F (fromBlocks 1 A12 A21 (B' * E' + A21 * A12)) c0 r0 := by
  have hXu := isUnit_det_of_charpoly h0 X hX
  have hXX : X * X⁻¹ = 1 := Matrix.mul_nonsing_inv X hXu
  have hXX' : X⁻¹ * X = 1 := Matrix.nonsing_inv_mul X hXu
  have hEE : E' * E'⁻¹ = 1 := Matrix.mul_nonsing_inv E' hE'
  have hEE' : E'⁻¹ * E' = 1 := Matrix.nonsing_inv_mul E' hE'
  have hinv : (fromBlocks X⁻¹ (X⁻¹ * A12) 0 E')⁻¹ = fromBlocks X (-(A12 * E'⁻¹)) 0 E'⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, hXX', hEE, Matrix.mul_neg,
      ← Matrix.mul_assoc, Matrix.mul_assoc (X⁻¹ * A12)]
    simp [Matrix.fromBlocks_one]
  have hdet : IsUnit (fromBlocks X⁻¹ (X⁻¹ * A12) 0 E').det := by
    rw [Matrix.det_fromBlocks_zero₂₁]
    exact (Matrix.isUnit_nonsing_inv_det X hXu).mul hE'
  have hXc : aeval X φ = 0 := by rw [← hX]; exact Matrix.aeval_self_charpoly X
  refine ⟨fromBlocks X 0 (A21 * X) B', fromBlocks X⁻¹ (X⁻¹ * A12) 0 E', hdet, ?_, hCB, ?_, ?_, ?_⟩
  · rw [fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, hXX, Matrix.mul_assoc, Matrix.mul_one]
    rw [← Matrix.mul_assoc X X⁻¹ A12, hXX, Matrix.one_mul, add_comm]
  · rw [hinv]; exact hCE
  · intro v hv
    rw [aeval_fromBlocks_lower, hXc] at hv
    apply hc0
    ext i
    have := congrFun hv (Sum.inl i)
    simpa [fromBlocks_mulVec] using this.symm
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hr0
    refine ⟨Sum.elim (Pi.single i 1) 0, ?_, ?_⟩
    · rw [hinv, aeval_fromBlocks_upper, hXc]
      ext j
      rcases j with j | j <;> simp [fromBlocks_mulVec]
    · simpa [dotProduct, Fintype.sum_sum_type, Pi.single_apply] using hi

end CFSG.LeanEval.Ore.GLCore
