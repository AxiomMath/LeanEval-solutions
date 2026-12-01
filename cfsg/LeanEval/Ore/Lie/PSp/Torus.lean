module

public import CFSG.Open.StatedDefs

/-!
# Symplectic matrices: building blocks for the large-field `PSp` argument
-/

public section

namespace CFSG.LeanEval.Ore.PSpTorus

open CFSG.Open Matrix

variable {n : ℕ} {K : Type} [Field K]

/-- the standard symplectic form -/
@[expose] def Jm (n : ℕ) (K : Type) [Field K] : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K :=
  Matrix.fromBlocks 0 1 (-1) 0

lemma Jm_mul_Jm : Jm n K * Jm n K = -1 := by
  simp [Jm, Matrix.fromBlocks_multiply]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply]

@[expose] def IsSp (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) : Prop :=
  Mᵀ * Jm n K * M = Jm n K

@[expose] def uU (b : Matrix (Fin n) (Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K :=
  Matrix.fromBlocks 1 b 0 1
@[expose] def uL (c : Matrix (Fin n) (Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K :=
  Matrix.fromBlocks 1 0 c 1
@[expose] def dm (l : Fin n → K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K :=
  Matrix.fromBlocks (Matrix.diagonal l) 0 0 (Matrix.diagonal (fun i => (l i)⁻¹))

lemma isSp_uU {b : Matrix (Fin n) (Fin n) K} (hb : bᵀ = b) : IsSp (uU b) := by
  simp [IsSp, uU, Jm, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, hb]

lemma isSp_uL {c : Matrix (Fin n) (Fin n) K} (hc : cᵀ = c) : IsSp (uL c) := by
  simp [IsSp, uL, Jm, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, hc]

lemma isSp_dm {l : Fin n → K} (hl : ∀ i, l i ≠ 0) : IsSp (dm l) := by
  have h1 : Matrix.diagonal l * Matrix.diagonal (fun i => (l i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; simp [hl i]
  have h2 : Matrix.diagonal (fun i => (l i)⁻¹) * Matrix.diagonal l = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; simp [hl i]
  simp only [IsSp, dm, Jm, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.diagonal_transpose, Matrix.transpose_zero, mul_zero, zero_mul, add_zero, zero_add,
    Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_zero,
    Matrix.zero_mul, neg_zero, h1, h2, Matrix.mul_assoc]


lemma IsSp.mul {M N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K} (hM : IsSp M) (hN : IsSp N) :
    IsSp (M * N) := by
  unfold IsSp at *
  rw [Matrix.transpose_mul]
  calc N ᵀ * Mᵀ * Jm n K * (M * N) = Nᵀ * (Mᵀ * Jm n K * M) * N := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hM, hN]

lemma IsSp.invertible {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K} (hM : IsSp M) :
    (-(Jm n K * Mᵀ * Jm n K)) * M = 1 := by
  have : (-(Jm n K * Mᵀ * Jm n K)) * M = -(Jm n K * (Mᵀ * Jm n K * M)) := by
    simp only [Matrix.neg_mul, Matrix.mul_assoc]
  rw [this, hM, Jm_mul_Jm, neg_neg]

/-- the element of `Sp` with matrix `M` -/
@[expose] def spGL (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) (hM : IsSp M) : StatedSp n K :=
  ⟨⟨M, -(Jm n K * Mᵀ * Jm n K), mul_eq_one_comm.1 hM.invertible, hM.invertible⟩,
    Subgroup.subset_closure (by
      show Mᵀ * Jm n K * M = Jm n K
      exact hM)⟩

lemma spGL_coe (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) (hM : IsSp M) :
    (((spGL M hM : StatedSp n K) : GL (Fin n ⊕ Fin n) K) : Matrix _ _ K) = M := rfl

lemma spGL_mul {M N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K} (hM : IsSp M) (hN : IsSp N) :
    spGL M hM * spGL N hN = spGL (M * N) (hM.mul hN) := by
  apply Subtype.ext; apply Units.ext; rfl

lemma spGL_inv {M N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K} (hM : IsSp M) (hN : IsSp N)
    (h : M * N = 1) : (spGL M hM)⁻¹ = spGL N hN := by
  symm
  apply eq_inv_of_mul_eq_one_left
  rw [spGL_mul]
  apply Subtype.ext; apply Units.ext; exact mul_eq_one_comm.1 h

lemma spGL_ext {M N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K} (hM : IsSp M) (hN : IsSp N)
    (h : M = N) : spGL M hM = spGL N hN := by subst h; rfl

end CFSG.LeanEval.Ore.PSpTorus
