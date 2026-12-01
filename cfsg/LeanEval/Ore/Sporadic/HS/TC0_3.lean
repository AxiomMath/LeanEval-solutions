module

public import LeanEval.Ore.Sporadic.HS.Tree
public import LeanEval.Ore.Sporadic.HS.DataT0

/-! # Certificate chunk for Higman–Sims group HS

One slice of the kernel-checked certificate used in the Ore argument for Higman–Sims group HS (every element is a commutator, via class-partition / pair-covering data checked by `decide +kernel`; see the group's top-level file and BLUEPRINT.md). This file proves `tc0_3`: boolean checks of a fixed range of the generated certificate data; the split into small files keeps each kernel evaluation within memory/time limits. The file is machine generated: no hand-written mathematics.
-/

public section

namespace CFSG.LeanEval.Ore.HS

theorem tc0_3 : treeRange LETLIT ELS0 PAR0 LAB0 415 138 = true := by
  set_option maxRecDepth 100000 in
  decide +kernel

end CFSG.LeanEval.Ore.HS
