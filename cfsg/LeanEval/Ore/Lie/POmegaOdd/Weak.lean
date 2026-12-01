module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Weak regularity of `s ∈ GL_n(K)`: no eigenvalue `1`, no two eigenvalues with product `1`
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix

variable {n : ℕ} {K : Type} [Field K]

/-- Pairs `i < j`. -/
abbrev Pair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- Second compound matrix `∧²s` (entries `s_ik s_jl - s_il s_jk`). -/
@[expose] def compound2 (s : Matrix (Fin n) (Fin n) K) : Matrix (Pair n) (Pair n) K :=
  fun a b => s a.1.1 b.1.1 * s a.1.2 b.1.2 - s a.1.1 b.1.2 * s a.1.2 b.1.1

/-- **Weak regularity**: `s` has no eigenvalue `1` and no two eigenvalues (distinct indices, with multiplicity,
over `K̄`) with product `1`. -/
@[expose] def WeakReg (s : Matrix (Fin n) (Fin n) K) : Prop :=
  (s - 1).det ≠ 0 ∧ (compound2 s - 1).det ≠ 0

end CFSG.LeanEval.Ore
