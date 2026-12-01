module

public import LeanEval.Ore.Sporadic.HS.Tree
public import LeanEval.Ore.Sporadic.HS.DataT1

/-! # Certificate chunk for Higman–Sims group HS

One slice of the kernel-checked certificate used in the Ore argument for Higman–Sims group HS (every element is a commutator, via class-partition / pair-covering data checked by `decide +kernel`; see the group's top-level file and BLUEPRINT.md). This file proves `tc1_1`: boolean checks of a fixed range of the generated certificate data; the split into small files keeps each kernel evaluation within memory/time limits. The file is machine generated: no hand-written mathematics.
-/

public section

namespace CFSG.LeanEval.Ore.HS

theorem tc1_1 : treeRange LETLIT ELS1 PAR1 LAB1 141 139 = true := by
  set_option maxRecDepth 100000 in
  decide +kernel

end CFSG.LeanEval.Ore.HS
