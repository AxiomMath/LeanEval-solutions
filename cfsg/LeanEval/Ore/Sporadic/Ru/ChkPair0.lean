module

public import LeanEval.Ore.Sporadic.Ru.Data
public import LeanEval.Ore.Sporadic.CertKitFast.Decomp
public import LeanEval.Ore.Sporadic.CertKitFast.ClassChunk

/-! # Certificate chunk for Rudvalis group Ru

One slice of the kernel-checked certificate used in the Ore argument for Rudvalis group Ru (every element is a commutator, via class-partition / pair-covering data checked by `decide +kernel`; see the group's top-level file and BLUEPRINT.md). This file proves `pair_0`, `pair_1`, `pair_2`, `pair_3`: boolean checks of a fixed range of the generated certificate data; the split into small files keeps each kernel evaluation within memory/time limits. The file is machine generated: no hand-written mathematics.
-/

public section

namespace CFSG.LeanEval.Ore.CertKitFast.Ru

set_option maxRecDepth 1000000

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pair_0 : (List.range data.K).all (fun k => !decide (0 < k) || data.pairOK 0 k) = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pair_1 : (List.range data.K).all (fun k => !decide (1 < k) || data.pairOK 1 k) = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pair_2 : (List.range data.K).all (fun k => !decide (2 < k) || data.pairOK 2 k) = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pair_3 : (List.range data.K).all (fun k => !decide (3 < k) || data.pairOK 3 k) = true := by decide +kernel


end CFSG.LeanEval.Ore.CertKitFast.Ru
