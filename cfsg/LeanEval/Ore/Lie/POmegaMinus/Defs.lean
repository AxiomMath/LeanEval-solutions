module

public import CFSG.Open.StatedDefs

/-!
# Ω⁻ matrix model: embedding Ω⁻_{2m} ↪ Ω⁻_{2m+2}  (sub-lemma 1, skeleton)

`OmegaM m K b c` is the matrix model `StatedOmega (minusQuadCore m K b c)` on the index type
`Fin m ⊕ Fin m ⊕ Fin 2`; the node's `StatedQuadMinus n K b c` is `minusQuadCore (n-1) K b c`.
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open CFSG.Open

/-- Index type of the minus-type quadratic form of Witt index `m`. -/
abbrev Idx (m : ℕ) := Fin m ⊕ Fin m ⊕ Fin 2

/-- The minus-type quadratic form of Witt index `m` (dimension `2m+2`). -/
@[expose] def Q (m : ℕ) (K : Type) [Field K] (b c : K) (v : Idx m → K) : K :=
  CFSG.MatrixModel.minusQuadCore m K b c v

/-- The matrix model of Ω⁻_{2m+2}(K). -/
abbrev OmegaM (m : ℕ) (K : Type) [Field K] (b c : K) : Subgroup (Matrix.GeneralLinearGroup (Idx m) K) :=
  StatedOmega (Q m K b c)

/-- Polar form of a quadratic form. -/
@[expose] def polar {ι K : Type} [Field K] (Q : (ι → K) → K) (v w : ι → K) : K := Q (v + w) - Q v - Q w

end CFSG.LeanEval.Ore.OmegaMinus
