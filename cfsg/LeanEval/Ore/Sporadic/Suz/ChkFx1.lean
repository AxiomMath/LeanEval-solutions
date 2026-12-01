module

public import LeanEval.Ore.Sporadic.Suz.Data
public import LeanEval.Ore.Sporadic.CertKitFast.Decomp

/-! # Certificate chunk for Suzuki group Suz

One slice of the kernel-checked certificate used in the Ore argument for Suzuki group Suz (every element is a commutator, via class-partition / pair-covering data checked by `decide +kernel`; see the group's top-level file and BLUEPRINT.md). This file proves `fx_1`: boolean checks of a fixed range of the generated certificate data; the split into small files keeps each kernel evaluation within memory/time limits. The file is machine generated: no hand-written mathematics.
-/

public section

namespace CFSG.LeanEval.Ore.CertKitFast.Suz

set_option maxRecDepth 1000000

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem fx_1 : [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41].all data.fxOKk = true := by decide +kernel


end CFSG.LeanEval.Ore.CertKitFast.Suz
