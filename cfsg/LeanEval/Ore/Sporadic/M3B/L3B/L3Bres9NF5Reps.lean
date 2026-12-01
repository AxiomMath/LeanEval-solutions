module

public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5Conj
public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5Words
public import LeanEval.Ore.Sporadic.M3B.Normal3.Gens

/-!
# `pair_cover_data`: the representatives (task; `BLUEPRINT-H9even.md` §7)

`y1 = Wg wY1` (rank-`4` involution), `repA k = Wg (wA k)` (`k < 4`), and the five residual pairs
`(repA (kOf i), repD i)`, `i < 5`: `repD i = y1` except `repD 2 = Wg wD4` (order `4`, square `y1`).
`PairReduced A D e` is the pair-cover statement for all cocycles.
-/

@[expose] public section

set_option linter.unusedSectionVars false

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.LeanEval.Ore.M3B
open scoped Matrix
open CFSG.LeanEval.Ore.M3B.N3 (Wg)

/-- `PairReduced A D e`: the pair-cover statement for `(A, D, e)` and all cocycles. -/
def PairReduced (A D : GL (Fin 12) (ZMod 3)) (e : ℕ) : Prop :=
  ∀ b3 b2 : Fin 12 → ZMod 3, PairHyp A D e b3 b2 → PairConcl A D b3 b2

/-- the fixed rank-`4` involution -/
noncomputable def y1 : GL (Fin 12) (ZMod 3) := Wg wY1

/-- the four `C(y1)`-classes of non-free elements of order `3` (types `(6,2),(6,0),(6,2),(6,2)`) -/
noncomputable def repA (k : ℕ) : GL (Fin 12) (ZMod 3) := Wg ([wA0, wA1, wA2, wA3].getD k [])

/-- the five residual `D` representatives -/
noncomputable def repD (i : ℕ) : GL (Fin 12) (ZMod 3) := if i = 2 then Wg wD4 else y1

/-- the index `k` of `A` belonging to the pair number `i` -/
def kOf (i : ℕ) : ℕ := [0, 1, 1, 2, 3].getD i 0

end CFSG.LeanEval.Ore.M
