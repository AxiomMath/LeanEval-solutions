module

public import LeanEval.Ore.Sporadic.MLoc.CgenDerive
public import LeanEval.Ore.Sporadic.MLoc.CgenSplit
public import LeanEval.Ore.Sporadic.MLoc.ExclSplit
public import LeanEval.Ore.Sporadic.MLoc.X25
public import LeanEval.Ore.Sporadic.MLoc.Excl3B
public import LeanEval.Ore.Sporadic.MLoc.Excl13.X13
public import LeanEval.Ore.Sporadic.MLoc.Good3A
public import LeanEval.Ore.Sporadic.MLoc.Good3A.Data
public import LeanEval.Ore.Sporadic.MLoc.Cgen2754
public import LeanEval.Ore.Sporadic.MLoc.C5B.InstanceFinal
public import LeanEval.Ore.Sporadic.M3B.Wire
public import LeanEval.Ore.Sporadic.MLoc.BigPair.GmatAsm

/-!
# Residual inputs of `H_Cgen` and `H_Excl`

One sorried theorem per Prop still missing in the assemblies `H_Cgen_of_parts` (`CgenAsm`) and
`H_Excl_of` (`ExclAsm`); wired in `MLoc/Inputs.lean`. The owning task is in each docstring.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence

/-- The 3A-rooted good-root input of `H_Cgen_of_parts` (`MLoc/Good3A.lean`; classes 39a, 78a only,
by CTblLib).  Route: `BLUEPRINT-Good3A.md`. -/
theorem residual_good3A : Good3A := good3A_of_data data_all

/-- `M3B/Wire.lean` (from the M-3B leaves `Leaf/*`, `L3B/Leaf*`). -/
theorem residual_CgL3B : CgL3B := cgL3B_holds

/-- `C(5B)` covering: `C5B/InstanceFinal.cgL5B_holds_C5B`. -/
theorem residual_CgL5B : CgL5B := C5B.cgL5B_holds_C5B

/-- Owner:. -/
theorem residual_H_Cgen_27 : H_Cgen_27 := H_Cgen_27_holds

/-- Owner:. -/
theorem residual_H_Cgen_54 : H_Cgen_54 := H_Cgen_54_holds

/-- `M3B/Wire.lean`. -/
theorem residual_ThreeBCore : ThreeBCore := threeBCore_holds

/-- `M3B/Wire.lean`. -/
theorem residual_X9 : X9 := x9_holds

/-- `MLoc/X25.lean` (modulo the census `involution_comm_of_twentyfive_dvd`). -/
theorem residual_X25 : X25 := X25_holds

/-- `MLoc/BigPair/GmatAsm.lean` (`hBigPair13_of`). -/
theorem residual_HBigPair13 : HBigPair13 := BigPair.hBigPair13_of

end CFSG.LeanEval.Ore.M
