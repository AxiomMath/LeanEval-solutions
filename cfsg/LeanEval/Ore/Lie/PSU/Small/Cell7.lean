module

public import LeanEval.Ore.Lie.PSU.Small.Cell6

/-!
# Odd cell lemma: the concrete block data for `P = ι ⊕ Fin 1` (S-P1, odd `n`)
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix

variable {K : Type} [Field K] {σ : K →+* K}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `Q = diag(0, 1)` on `ι ⊕ Fin 1` -/
@[expose] def Qo (K : Type) [Field K] (ι : Type) [DecidableEq ι] : Matrix (ι ⊕ Fin 1) (ι ⊕ Fin 1) K :=
  fromBlocks 0 0 0 1

/-- `X = (J; 0)` -/
@[expose] def Xo (J : Matrix ι ι K) : Matrix (ι ⊕ Fin 1) ι K := fromRows J 0

theorem adjM_fromRows {a b c : Type} (A : Matrix a c K) (B : Matrix b c K) :
    adjM σ (fromRows A B) = fromCols (adjM σ A) (adjM σ B) := by
  ext i (j | j) <;> simp [adjM]

theorem adjM_fromCols {a b c : Type} (A : Matrix c a K) (B : Matrix c b K) :
    adjM σ (fromCols A B) = fromRows (adjM σ A) (adjM σ B) := by
  ext (i | i) j <;> simp [adjM]

theorem Qo_mul (B : Matrix ι ι K) (e : Matrix (Fin 1) ι K) :
    Qo K ι * fromRows B e = fromRows 0 e := by
  ext (i | i) j
  · simp [Qo, Matrix.mul_apply, fromBlocks]
  · have : i = 0 := Subsingleton.elim _ _
    subst this; simp [Qo, Matrix.mul_apply, fromBlocks]

theorem Xo_mul (J D : Matrix ι ι K) : Xo J * D = fromRows (J * D) 0 := by
  ext (i | i) j <;> simp [Xo, Matrix.mul_apply]

theorem fromCols_mul_fromRows' {a b c d : Type} [Fintype a] [Fintype b]
    (A : Matrix c a K) (A' : Matrix c b K) (B : Matrix a d K) (B' : Matrix b d K) :
    fromCols A A' * fromRows B B' = A * B + A' * B' := by
  ext i j; simp [Matrix.mul_apply, Fintype.sum_sum_type]

theorem L1 (J B D : Matrix ι ι K) (e : Matrix (Fin 1) ι K) :
    adjM σ (fromRows B e) * (Qo K ι * fromRows B e + Xo J * D) +
      adjM σ D * (adjM σ (Xo J) * fromRows B e) =
    adjM σ e * e + adjM σ B * (J * D) + adjM σ D * (adjM σ J * B) := by
  have h : fromRows (0 : Matrix ι ι K) e + fromRows (J * D) (0 : Matrix (Fin 1) ι K) =
      fromRows (J * D) e := by
    ext (i | i) j <;> simp
  rw [Qo_mul, Xo_mul, h, Xo, adjM_fromRows, adjM_fromRows, adjM_zero, fromCols_mul_fromRows',
    fromCols_mul_fromRows']
  simp only [Matrix.zero_mul, add_zero]
  abel

end CFSG.LeanEval.Ore.SUn.Cell
