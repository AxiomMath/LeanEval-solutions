module

public import LeanEval.Ore.Lie.ExcResidue.TorusInv
public import LeanEval.Ore.Lie.ExcSmall.LeviInst

/-!
# Level-flipping words `w = w₀ · w₀^J` for `G2`, `E7`, `E8` (T-torus, part C)

`wordImage τ w` sends `α` to `-(w₀^J α)`, so it flips the `routePNode` coordinate of every root
(`hnode_*`), and it reverses the `routePJ` path (`hw_*`).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcSmall

/-- a word given by node indices -/
@[expose] def wordOf (τ : Tag) (l : List ℕ) : List (Fin τ.rank) :=
  l.filterMap fun n => if h : n < τ.rank then some ⟨n, h⟩ else none

@[expose] def wordG2 : List (Fin Tag.G2.rank) := wordOf Tag.G2 [1, 0, 1, 0, 1, 0, 1]
@[expose] def wordE7 : List (Fin Tag.E7.rank) := wordOf Tag.E7 [6, 5, 4, 3, 2, 1, 3, 4, 5, 6, 0, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6, 0, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 2, 3, 0, 2, 1, 3, 0, 2, 1, 0, 0, 2, 3, 4, 5, 6, 0, 2, 3, 4, 5, 0, 2, 3, 4, 0, 2, 3, 0, 2, 0]
@[expose] def wordE8 : List (Fin Tag.E8.rank) := wordOf Tag.E8 [7, 6, 5, 4, 3, 2, 1, 3, 4, 5, 6, 0, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6, 7, 6, 5, 4, 3, 2, 1, 3, 4, 5, 6, 0, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6, 7, 6, 5, 4, 3, 2, 1, 3, 4, 5, 6, 0, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6, 0, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 2, 3, 0, 2, 1, 3, 0, 2, 1, 0, 0, 2, 3, 4, 5, 6, 7, 0, 2, 3, 4, 5, 6, 0, 2, 3, 4, 5, 0, 2, 3, 4, 0, 2, 3, 0, 2, 0]

end CFSG.LeanEval.Ore.ExcResidue
