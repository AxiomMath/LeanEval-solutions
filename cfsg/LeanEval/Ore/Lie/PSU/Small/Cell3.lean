module

public import LeanEval.Ore.Lie.PSU.Small.Cell2

/-!
# Cell lemma at block level (S-P1)

`g' = [[A,B],[C,D]]` unitary for `[[0,J],[J,0]]`: some `Z` with `J Z + Z^† J = 0` (so that
`[[1,0],[Z,1]]` is unitary) makes `D + Z B` invertible.
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix

variable {K : Type} [Field K] {σ : K →+* K}

/-- The hyperbolic form in block shape. -/
@[expose] def Jb {ι : Type} (K : Type) [Field K] [DecidableEq ι] (J : Matrix ι ι K) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) K := fromBlocks 0 J J 0

theorem unit_mulVec_inj {n : Type} [Fintype n] [DecidableEq n] {M : Matrix n n K} (h : IsUnit M)
    {x : n → K} (hx : M.mulVec x = 0) : x = 0 :=
  Matrix.mulVec_injective_iff_isUnit.2 h (by simpa using hx)

theorem cell_block {ι : Type} [Fintype ι] [DecidableEq ι]
    (hσ : ∀ x, σ (σ x) = x) (c : K) (hc0 : c ≠ 0) (hc : σ c = -c)
    (J : Matrix ι ι K) (hJ : adjM σ J = J) (hJJ : J * J = 1)
    (g : Matrix (ι ⊕ ι) (ι ⊕ ι) K) (hu : IsUnit g)
    (hg : adjM σ g * Jb K J * g = Jb K J) :
    ∃ Z : Matrix ι ι K, J * Z + adjM σ Z * J = 0 ∧
      IsUnit (g.toBlocks₂₂ + Z * g.toBlocks₁₂) := by
  obtain ⟨A, B, C, D, rfl⟩ : ∃ A B C D, g = fromBlocks A B C D :=
    ⟨g.toBlocks₁₁, g.toBlocks₁₂, g.toBlocks₂₁, g.toBlocks₂₂, (fromBlocks_toBlocks g).symm⟩
  simp only [toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₂]
  have h22 := congrArg Matrix.toBlocks₂₂ hg
  simp only [Jb, adjM_fromBlocks, fromBlocks_multiply, toBlocks_fromBlocks₂₂] at h22
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero] at h22
  have hskew : adjM σ B * (J * D) + adjM σ (J * D) * B = 0 := by
    rw [adjM_mul, hJ, ← h22]; simp only [Matrix.mul_assoc]; abel
  obtain ⟨S, hS, hSu⟩ := core hσ c hc0 hc B (J * D) hskew (by
    intro x h1 h2
    have h3 : D.mulVec x = 0 := by
      have := congrArg J.mulVec h2
      rwa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hJJ, Matrix.one_mul, Matrix.mulVec_zero] at this
    have : (Sum.elim (0 : ι → K) x) = 0 := by
      apply unit_mulVec_inj hu
      ext (i | i) <;> simp [fromBlocks_mulVec, h1, h3]
    funext i; simpa using congrFun this (Sum.inr i))
  refine ⟨J * S, ?_, ?_⟩
  · rw [adjM_mul, hJ, hS]; simp only [Matrix.neg_mul, ← Matrix.mul_assoc, hJJ, Matrix.one_mul]
    rw [Matrix.mul_assoc S, hJJ, Matrix.mul_one]; simp
  · have : D + J * S * B = J * (J * D + S * B) := by
      rw [Matrix.mul_add, ← Matrix.mul_assoc, hJJ, Matrix.one_mul, Matrix.mul_assoc]
    rw [this]
    exact (unitOf J J hJJ hJJ).mul hSu

end CFSG.LeanEval.Ore.SUn.Cell
