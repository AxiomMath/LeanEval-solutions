module

public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank

public section

namespace CFSG.LeanEval.Ore

open Matrix

/-- unit lower triangular with nonzero subdiagonal -/
@[expose] def RegUnitLower {n : ℕ} {K : Type*} [Field K] (L : Matrix (Fin n) (Fin n) K) : Prop :=
  (∀ i j : Fin n, i < j → L i j = 0) ∧ (∀ i, L i i = 1) ∧
    ∀ i j : Fin n, (j : ℕ) + 1 = i → L i j ≠ 0

/-- unit upper triangular with nonzero superdiagonal -/
@[expose] def RegUnitUpper {n : ℕ} {K : Type*} [Field K] (U : Matrix (Fin n) (Fin n) K) : Prop :=
  (∀ i j : Fin n, j < i → U i j = 0) ∧ (∀ i, U i i = 1) ∧
    ∀ i j : Fin n, (i : ℕ) + 1 = j → U i j ≠ 0

/-- non-scalar with `rank (A - 1) ≥ 2` -/
@[expose] def GoodMat {N : ℕ} {K : Type*} [Field K] (A : Matrix (Fin N) (Fin N) K) : Prop :=
  (∀ c : K, A ≠ c • 1) ∧ 2 ≤ (A - 1).rank

end CFSG.LeanEval.Ore
