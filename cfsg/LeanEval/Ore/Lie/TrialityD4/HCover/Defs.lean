module

public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Tensor-cube matrices over a ring (`SL₂ ⊗ SL₂^(3) ⊗ SL₂^(9)`)

Definitions for the `³D₄(3)` computation: entrywise cube `frobM`, the 8-dimensional tensor
`tens M = M ⊗ M^(3) ⊗ M^(9)`, companion matrices `comp t` of `x² - t x + 1` and a flattening of
tensor indices.
-/

@[expose] public section

namespace CFSG.LeanEval.Ore.HCover

open Matrix Kronecker

variable {R : Type*} [CommRing R]

/-- Entrywise cube (Frobenius twist `M ↦ M^(3)` in characteristic 3). -/
def frobM (M : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R := M.map fun x => x ^ 3

/-- The 8-dimensional tensor `M ⊗ M^(3) ⊗ M^(9)`. -/
def tens (M : Matrix (Fin 2) (Fin 2) R) : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) R :=
  (M ⊗ₖ frobM M) ⊗ₖ frobM (frobM M)

/-- Companion matrix of `x² - t x + 1`. -/
def comp (t : R) : Matrix (Fin 2) (Fin 2) R := !![0, -1; 1, t]

/-- Flattening of the index of the tensor. -/
def flat (r : (Fin 2 × Fin 2) × Fin 2) : ℕ := 4 * r.1.1.val + 2 * r.1.2.val + r.2.val

end CFSG.LeanEval.Ore.HCover
