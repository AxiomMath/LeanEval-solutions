module

public import LeanEval.Ore.Lie.PSU.Small.Cell7

/-!
# Odd cell lemma: the Heisenberg-type lower unipotent element (S-P1, odd `n`)

`z = [[U, 0], [Y, 1]]` with `U = [[1,0],[v,1]]`, `Y = (Z | w)`, `w = -J v^†`,
`J Z + Z^† J + v^† v = 0`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix

variable {K : Type} [Field K] {σ : K →+* K}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `U = [[1,0],[v,1]]` -/
@[expose] def Uo (v : Matrix (Fin 1) ι K) : Matrix (ι ⊕ Fin 1) (ι ⊕ Fin 1) K := fromBlocks 1 0 v 1

/-- `Y = (Z | w)` -/
@[expose] def Yo (Z : Matrix ι ι K) (w : Matrix ι (Fin 1) K) : Matrix ι (ι ⊕ Fin 1) K := fromCols Z w

theorem Uo_inv (v : Matrix (Fin 1) ι K) : Uo v * Uo (-v) = 1 ∧ Uo (-v) * Uo v = 1 := by
  constructor <;> simp [Uo, fromBlocks_multiply]

theorem Uo_det (v : Matrix (Fin 1) ι K) : (Uo v).det = 1 := by
  simp [Uo, det_fromBlocks_zero₁₂]

theorem Yo_mul (Z B : Matrix ι ι K) (w : Matrix ι (Fin 1) K) (e : Matrix (Fin 1) ι K) :
    Yo Z w * fromRows B e = Z * B + w * e := fromCols_mul_fromRows' _ _ _ _

theorem Uo_X (J : Matrix ι ι K) (v : Matrix (Fin 1) ι K) : adjM σ (Uo v) * Xo J = Xo J := by
  have : adjM σ (Uo v) = fromBlocks 1 (adjM σ v) 0 1 := by
    simp [Uo, adjM_fromBlocks, adjM_one, adjM_zero]
  rw [this, Xo]
  ext (i | i) j <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

theorem fromRows_mul_fromCols' {a b c d : Type} [Fintype c]
    (A : Matrix a c K) (A' : Matrix b c K) (B : Matrix c d K) (B' : Matrix c b K) :
    fromRows A A' * fromCols B B' = fromBlocks (A * B) (A * B') (A' * B) (A' * B') := by
  ext (i | i) (j | j) <;> simp [Matrix.mul_apply]

theorem XY_eq (J Z : Matrix ι ι K) (w : Matrix ι (Fin 1) K) :
    Xo J * Yo Z w = fromBlocks (J * Z) (J * w) 0 0 := by
  simp [Xo, Yo, fromRows_mul_fromCols']

theorem Uo_Q (hσ : ∀ x, σ (σ x) = x) (J : Matrix ι ι K) (hJ : adjM σ J = J) (hJJ : J * J = 1)
    (v : Matrix (Fin 1) ι K) (Z : Matrix ι ι K)
    (hZ : J * Z + adjM σ Z * J + adjM σ v * v = 0) :
    adjM σ (Uo v) * Qo K ι * Uo v + adjM σ (Uo v) * Xo J * Yo Z (-(J * adjM σ v)) +
      adjM σ (Yo Z (-(J * adjM σ v))) * adjM σ (Xo J) * Uo v = Qo K ι := by
  have hXU : adjM σ (Xo J) * Uo v = adjM σ (Xo J) := by
    have := congrArg (adjM σ) (Uo_X (σ := σ) J v)
    rwa [adjM_mul, adjM_adjM hσ] at this
  rw [Matrix.mul_assoc _ (adjM σ (Xo J)), hXU, Uo_X, ← adjM_mul, XY_eq]
  have hU : adjM σ (Uo v) = fromBlocks 1 (adjM σ v) 0 1 := by
    simp [Uo, adjM_fromBlocks, adjM_one, adjM_zero]
  rw [hU, adjM_fromBlocks]
  simp only [Qo, Uo, fromBlocks_multiply, adjM_zero, Matrix.mul_neg, adjM_neg, adjM_mul, hJ,
    adjM_adjM hσ, Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one, add_zero,
    zero_add, fromBlocks_add]
  rw [fromBlocks_inj]
  refine ⟨?_, ?_, ?_, rfl⟩
  · rw [← hZ]; abel
  · rw [← Matrix.mul_assoc, hJJ, Matrix.one_mul]; simp
  · rw [Matrix.mul_assoc, hJJ, Matrix.mul_one]; simp

end CFSG.LeanEval.Ore.SUn.Cell
