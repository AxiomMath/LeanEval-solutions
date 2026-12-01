module

public import LeanEval.Ore.Lie.PSU.Small.Cell5

/-!
# Odd cell lemma, abstract two-block level (S-P1, odd `n`)

Form `[[Q, X], [X^†, 0]]` on `P ⊕ ι`.  Lower parabolic elements `z = [[U, 0], [Y, 1]]` change the
column block `(g₁₂; g₂₂)` to `(U g₁₂; g₂₂ + Y g₁₂)`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix

variable {K : Type} [Field K] {σ : K →+* K}
variable {P ι : Type} [Fintype P] [Fintype ι] [DecidableEq P] [DecidableEq ι]

/-- the form `[[Q, X], [X^†, 0]]` -/
@[expose] def Jo (σ : K →+* K) (Q : Matrix P P K) (X : Matrix P ι K) : Matrix (P ⊕ ι) (P ⊕ ι) K :=
  fromBlocks Q X (adjM σ X) 0

theorem conj_blocks (U Ui : Matrix P P K) (Y : Matrix ι P K) (g11 : Matrix P P K)
    (g12 : Matrix P ι K) (g21 : Matrix ι P K) (g22 : Matrix ι ι K) :
    ((fromBlocks U 0 Y (1 : Matrix ι ι K)) * fromBlocks g11 g12 g21 g22 * fromBlocks Ui 0 (-(Y * Ui)) (1 : Matrix ι ι K) :
      Matrix (P ⊕ ι) (P ⊕ ι) K).toBlocks₂₂ = g22 + Y * g12 ∧
    ((fromBlocks U 0 Y (1 : Matrix ι ι K)) * fromBlocks g11 g12 g21 g22 * fromBlocks Ui 0 (-(Y * Ui)) (1 : Matrix ι ι K) :
      Matrix (P ⊕ ι) (P ⊕ ι) K).toBlocks₁₂ = U * g12 := by
  constructor
  · simp [fromBlocks_multiply, add_comm]
  · simp [fromBlocks_multiply]

theorem z_mul_inv (U Ui : Matrix P P K) (Y : Matrix ι P K) (h1 : U * Ui = 1) (h2 : Ui * U = 1) :
    (fromBlocks U 0 Y 1 : Matrix (P ⊕ ι) (P ⊕ ι) K) * fromBlocks Ui 0 (-(Y * Ui)) (1 : Matrix ι ι K) = 1 ∧
    (fromBlocks Ui 0 (-(Y * Ui)) (1 : Matrix ι ι K) : Matrix (P ⊕ ι) (P ⊕ ι) K) * fromBlocks U 0 Y (1 : Matrix ι ι K) = 1 := by
  constructor
  · simp [fromBlocks_multiply, h1]
  · simp [fromBlocks_multiply, h2, Matrix.mul_assoc]

theorem z_unitary (hσ : ∀ x, σ (σ x) = x) (Q : Matrix P P K) (X : Matrix P ι K)
    (U : Matrix P P K) (Y : Matrix ι P K) (hUX : adjM σ U * X = X)
    (hQ : adjM σ U * Q * U + adjM σ U * X * Y + adjM σ Y * adjM σ X * U = Q) :
    adjM σ (fromBlocks U 0 Y 1 : Matrix (P ⊕ ι) (P ⊕ ι) K) * Jo σ Q X * fromBlocks U 0 Y 1
      = Jo σ Q X := by
  have hXU : adjM σ X * U = adjM σ X := by
    have := congrArg (adjM σ) hUX
    rwa [adjM_mul, adjM_adjM hσ] at this
  simp only [Jo, adjM_fromBlocks, adjM_zero, adjM_one, fromBlocks_multiply, Matrix.zero_mul,
    Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, add_zero, zero_add, hUX, hXU]
  rw [hUX] at hQ
  have key : (adjM σ U * Q + adjM σ Y * adjM σ X) * U + X * Y = Q := by
    refine Eq.trans ?_ hQ
    simp only [Matrix.add_mul, Matrix.mul_assoc]; abel
  rw [key]

theorem isotropy (Q : Matrix P P K) (X : Matrix P ι K)
    (g11 : Matrix P P K) (g12 : Matrix P ι K) (g21 : Matrix ι P K) (g22 : Matrix ι ι K)
    (hg : adjM σ (fromBlocks g11 g12 g21 g22 : Matrix (P ⊕ ι) (P ⊕ ι) K) * Jo σ Q X *
      fromBlocks g11 g12 g21 g22 = Jo σ Q X) :
    adjM σ g12 * (Q * g12 + X * g22) + adjM σ g22 * (adjM σ X * g12) = 0 := by
  have := congrArg Matrix.toBlocks₂₂ hg
  simp [Jo, adjM_fromBlocks, fromBlocks_multiply] at this
  rw [← this]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]; abel

end CFSG.LeanEval.Ore.SUn.Cell
