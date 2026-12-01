module

public import LeanEval.Ore.Sporadic.BD.P3A.SideDefs
public import LeanEval.Ore.Sporadic.BD.P3A.S0Facts
public import LeanEval.Ore.Sporadic.B.P3A.TreeW0
public import LeanEval.Ore.Sporadic.B.P3A.TreeW1
public import LeanEval.Ore.Sporadic.B.P3A.TreeW2
public import LeanEval.Ore.Sporadic.B.P3A.TreeW3
public import LeanEval.Ore.Sporadic.B.P3A.TreeW4
public import LeanEval.Ore.Sporadic.B.P3A.TreeW5
public import LeanEval.Ore.Sporadic.B.P3A.TreeW6
public import LeanEval.Ore.Sporadic.B.P3A.TreeW7
public import LeanEval.Ore.Sporadic.B.P3A.TreeW8
public import LeanEval.Ore.Sporadic.B.P3A.TreeW9
public import LeanEval.Ore.Sporadic.B.P3A.TreeW10
public import LeanEval.Ore.Sporadic.B.P3A.TreeW11
public import LeanEval.Ore.Sporadic.B.P3A.TreeW12
public import LeanEval.Ore.Sporadic.B.P3A.TreeW13
public import LeanEval.Ore.Sporadic.B.P3A.TreeW14
public import LeanEval.Ore.Sporadic.B.P3A.TreeW15
public import LeanEval.Ore.Sporadic.B.P3A.TreeW16
public import LeanEval.Ore.Sporadic.B.P3A.TreeW17
public import LeanEval.Ore.Sporadic.B.P3A.GWords
public import LeanEval.Ore.Sporadic.B.P3A.TreeBase

/-!
# P3A: the 18 tree commutator witnesses for `s0 = regS 37` (open)
-/

public section

namespace CFSG.HardMathSupport.Dickson.I271

open CFSG.Monster.B CFSG.Monster.B.TwoA CFSG.Monster.B.TwoA.Amalgam CFSG.Monster.B.Fischer
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.Sporadic.Bridge CFSG.Sporadic.Bridge.TwoGen
  CFSG.LeanEval.Ore.P3A CFSG.LeanEval.Ore.Fi22S CFSG.Blueprint CFSG.Monster.Existence
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BSeven

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

attribute [local instance] commutatorElement

/-- the tree table of `treeSpecs` agrees with the tree words `gTrees` of `GWords`. -/
theorem treeSpecs_eq (i : Fin 19) :
    treeSpecs.getD (i : Nat) dTree = CFSG.LeanEval.Ore.P3AG.gTrees.getD (i : Nat) CFSG.LeanEval.Ore.P3AG.dT := by
  fin_cases i <;> rfl

set_option maxRecDepth 100000 in
/-- The 18 tree witnesses: each `s0 · treeQ C D (spec i)` is a commutator. -/
theorem side_tree : TreeFacts (regS 37) (regS 110) (regS 161) := by
  intro i
  rw [treeSpecs_eq]
  fin_cases i
  · exact CFSG.LeanEval.Ore.P3AG.wit_0
  · exact CFSG.LeanEval.Ore.P3AG.wit_1
  · exact CFSG.LeanEval.Ore.P3AG.wit_2
  · exact CFSG.LeanEval.Ore.P3AG.wit_3
  · exact CFSG.LeanEval.Ore.P3AG.wit_4
  · exact CFSG.LeanEval.Ore.P3AG.wit_5
  · exact CFSG.LeanEval.Ore.P3AG.wit_6
  · exact CFSG.LeanEval.Ore.P3AG.wit_7
  · exact CFSG.LeanEval.Ore.P3AG.wit_8
  · exact CFSG.LeanEval.Ore.P3AG.wit_9
  · exact CFSG.LeanEval.Ore.P3AG.wit_10
  · exact CFSG.LeanEval.Ore.P3AG.wit_11
  · exact CFSG.LeanEval.Ore.P3AG.wit_12
  · exact CFSG.LeanEval.Ore.P3AG.wit_13
  · exact CFSG.LeanEval.Ore.P3AG.wit_14
  · exact CFSG.LeanEval.Ore.P3AG.wit_15
  · exact CFSG.LeanEval.Ore.P3AG.wit_16
  · exact CFSG.LeanEval.Ore.P3AG.wit_17

end CFSG.HardMathSupport.Dickson.I271
