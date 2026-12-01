module

public import LeanEval.Ore.Sporadic.Ru.Data
public import LeanEval.Ore.Sporadic.CertKitFast.Decomp
public import LeanEval.Ore.Sporadic.CertKitFast.ClassChunk

/-! # Certificate chunk for Rudvalis group Ru

One slice of the kernel-checked certificate used in the Ore argument for Rudvalis group Ru (every element is a commutator, via class-partition / pair-covering data checked by `decide +kernel`; see the group's top-level file and BLUEPRINT.md). This file proves `ch_30_14`, `ch_30_15`: boolean checks of a fixed range of the generated certificate data; the split into small files keeps each kernel evaluation within memory/time limits. The file is machine generated: no hand-written mathematics.
-/

public section

namespace CFSG.LeanEval.Ore.CertKitFast.Ru

set_option maxRecDepth 1000000

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem ch_30_14 : data.classChunk 30 0 (14 * 200) 200 = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem ch_30_15 : data.classChunk 30 0 (15 * 200) 200 = true := by decide +kernel


end CFSG.LeanEval.Ore.CertKitFast.Ru
