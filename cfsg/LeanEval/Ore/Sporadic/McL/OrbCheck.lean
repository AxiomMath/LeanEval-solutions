module

public import LeanEval.Ore.Sporadic.McL.Facts

/-! # Certificate chunk for McLaughlin group McL

One slice of the kernel-checked certificate used in the Ore argument for McLaughlin group McL (every element is a commutator, via class-partition / pair-covering data checked by `decide +kernel`; see the group's top-level file and BLUEPRINT.md). This file proves `orbOK_true`: boolean checks of a fixed range of the generated certificate data; the split into small files keeps each kernel evaluation within memory/time limits. The file is machine generated: no hand-written mathematics.
-/

public section

namespace CFSG.LeanEval.Ore.McLS

theorem orbOK_true : orbOK = true := by decide +kernel

end CFSG.LeanEval.Ore.McLS
