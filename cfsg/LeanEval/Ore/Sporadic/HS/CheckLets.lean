module

public import LeanEval.Ore.Sporadic.HS.Tree

/-! # Certificate chunk for Higman–Sims group HS

One slice of the kernel-checked certificate used in the Ore argument for Higman–Sims group HS (every element is a commutator, via class-partition / pair-covering data checked by `decide +kernel`; see the group's top-level file and BLUEPRINT.md). This file proves `letsEq_true`, `LETLIT_valid'`: boolean checks of a fixed range of the generated certificate data; the split into small files keeps each kernel evaluation within memory/time limits. The file is machine generated: no hand-written mathematics.
-/

public section

namespace CFSG.LeanEval.Ore.HS

theorem letsEq_true : letsEq = true := by
  set_option maxRecDepth 100000 in
  decide +kernel

theorem LETLIT_valid' : ∀ e ∈ LETLIT, ValidTE e := LETLIT_valid letsEq_true

end CFSG.LeanEval.Ore.HS
