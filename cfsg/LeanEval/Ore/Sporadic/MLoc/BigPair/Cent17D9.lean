module

public import LeanEval.Ore.Sporadic.MLoc.BigPair.GmatInputs
public import LeanEval.Ore.Sporadic.MLoc.BigPair.Block13_17
public import LeanEval.Ore.Sporadic.MLoc.BigPair.Words17
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import LeanEval.Ore.Sporadic.MLoc.BigPair.Cent17Nine

/-! `cent17_not_dvd_9` (leaf of `P13_17.lean`) -/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.BigPair

open CFSG.Monster.Generated (Gmat)

/-- `9 ∤ |C(y)|` for `y` of order 17. -/
theorem cent17_not_dvd_9 (y : Gmat) (hy : orderOf y = 17) :
    ¬ 9 ∣ Nat.card (Subgroup.centralizer ({y} : Set Gmat)) :=
  cent17_not_dvd_9_Gmat y hy

end CFSG.LeanEval.Ore.M.BigPair
