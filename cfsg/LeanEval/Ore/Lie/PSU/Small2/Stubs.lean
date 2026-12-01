module

public import LeanEval.Ore.Lie.PSU.Small2.Defs
public import LeanEval.Ore.Lie.PSU.Small.EvenAssembly
public import LeanEval.Ore.Lie.PSU.Small.OddAssembly
public import LeanEval.Ore.Lie.PSU.RankGauss.Transfer
public import LeanEval.Ore.Lie.PSU.Small2.Q2T.C3
public import LeanEval.Ore.Lie.PSU.Small2.Q2T.StatedTwo
public import LeanEval.Ore.Lie.PSU.Small2.Cell.Even
public import LeanEval.Ore.Lie.PSU.Small2.CellOdd.Arch

/-!
# Small-`q` PSU: statements of the pieces consumed by the final assembly (piece A)

Sorried placeholders (owners in brackets).  `Assembly2.lean`/`Final2.lean` are proved from these.
* `cell_adjust_even/odd` (C1, faf22ea1 / psu-celladj)
* C3 and T are proved in `Q2T/C3.lean`, `Q2T/StatedTwo.lean` (psu-transv).
* the per-`q` dispatch to P2/O1 + N6 + the polynomial families is now `Dispatch.lean` (proved from
  `DataStubs.lean`).
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix CFSG.LeanEval.Ore.SU3 CFSG.LeanEval.Ore.SUn.Small2

variable {K : Type} [Field K] [Finite K] {σ : K →+* K} {m : ℕ}

/-- Levi data for the nonscalar Levi elements produced by C1 (even `n = m + m`). -/
@[expose] def LeviFactorEven' (q : ℕ) (σ : K →+* K) (m : ℕ) : Prop :=
  ∀ l : GL (Fin m) K, (l : Matrix (Fin m) (Fin m) K).det = σ (l : Matrix (Fin m) (Fin m) K).det →
    (∀ a : K, (l : Matrix (Fin m) (Fin m) K) ≠ a • 1) →
    LeviFactor (SUn σ (m + m)) (radU σ m) (radV σ m) (levElt σ m l)

/-- Levi data for the nonscalar Levi elements produced by C1 (odd `n = m + 1 + m`, `d = 1`). -/
@[expose] def LeviFactorOdd' (q : ℕ) (σ : K →+* K) (m : ℕ) : Prop :=
  ∀ l : GL (Fin m) K, (l : Matrix (Fin m) (Fin m) K).det = σ (l : Matrix (Fin m) (Fin m) K).det →
    (∀ a : K, (l : Matrix (Fin m) (Fin m) K) ≠ a • 1) →
    LeviFactor (SUn σ (m + 1 + m)) (radUO σ m) (radVO σ m) (levEltO σ m l 1)

end CFSG.LeanEval.Ore.SUn.Cell
