module

public import LeanEval.Ore.Sporadic.M3B.MainIn
public import LeanEval.Ore.Sporadic.M3B.L3B.X9Inst
public import LeanEval.Ore.Sporadic.M3B.L3B.CgL3BInst
public import LeanEval.Ore.Sporadic.M3B.Leaf.Hlift
public import LeanEval.Ore.Sporadic.M3B.Leaf.HP13
public import LeanEval.Ore.Sporadic.M3B.Leaf.HHxGe
public import LeanEval.Ore.Sporadic.M3B.Leaf.HRat
public import LeanEval.Ore.Sporadic.M3B.L3B.LeafHcls5
public import LeanEval.Ore.Sporadic.M3B.L3B.LeafH9nonfree
public import LeanEval.Ore.Sporadic.M3B.L3B.LeafHJ13
public import LeanEval.Ore.Sporadic.M3B.L3B.LeafCg13Three
public import LeanEval.Ore.Sporadic.M3B.L3B.LeafL3Bres
public import LeanEval.Ore.Sporadic.MLoc.Excl3B

/-!
# M-3B: the residual inputs `ThreeBCore`, `X9`, `CgL3B` from the nine M-3B leaves

`MainIn bridge_holds` comes from `mainIn_of` and the four leaves in `M3B/Leaf/`; then
`ThreeBCore` is `H3B_core_final`, `X9` is `X9Inst.x9_of`, `CgL3B` is `CgL3BInst.cgL3B_of`
(with the five leaves in `M3B/L3B/Leaf*.lean`).

This file is pure glue: it proves no new mathematics itself, but assembles the nine leaf
statements (`leaf_hlift`, `leaf_hP13`, `leaf_hHx_ge`, `leaf_hrat`, `leaf_Hcls5`,
`leaf_H9even`, `leaf_HJ13`, `leaf_Cg13Three`, `leaf_L3Bres`) into the three residual inputs
consumed by the sporadic-group argument (`MLoc/Excl3B`): the `3B`-core statement, the
"no order divisible by 9" statement `X9`, and the `3B` covering statement `CgL3B`.
-/

@[expose] public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

/-- `MainIn bridge_holds` from the four leaves. -/
theorem mainIn_holds : M3B.MainIn M3B.bridge_holds :=
  M3B.mainIn_of M3B.leaf_hlift M3B.leaf_hP13 M3B.leaf_hHx_ge M3B.leaf_hrat

/-- `HJ13` (leaf for the `J13` class) from the kernel `hker` and the Suz-side input `rho_no_39`. -/
theorem leaf_HJ13 : HJ13 := hj13_of_ker mainIn_holds.hker

/-- The `3B` core input. -/
theorem threeBCore_holds : ThreeBCore := M3B.H3B_core_final mainIn_holds

/-- No candidate has order divisible by 9. -/
theorem x9_holds : X9 := X9Inst.x9_of mainIn_holds leaf_Hcls5 leaf_H9even leaf_HJ13

/-- The `3B` covering input. -/
theorem cgL3B_holds : CgL3B :=
  CgL3BInst.cgL3B_of mainIn_holds leaf_Hcls5 leaf_Cg13Three leaf_L3Bres

end CFSG.LeanEval.Ore.M
