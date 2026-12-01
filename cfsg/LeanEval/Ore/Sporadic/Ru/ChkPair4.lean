module

public import LeanEval.Ore.Sporadic.Ru.Data
public import LeanEval.Ore.Sporadic.CertKitFast.Decomp
public import LeanEval.Ore.Sporadic.CertKitFast.ClassChunk

/-! # Certificate chunk for Rudvalis group Ru

One slice of the kernel-checked certificate used in the Ore argument for Rudvalis group Ru (every element is a commutator, via class-partition / pair-covering data checked by `decide +kernel`; see the group's top-level file and BLUEPRINT.md). This file proves `pair_16`, `pair_17`, `pair_18`, `pair_19`: boolean checks of a fixed range of the generated certificate data; the split into small files keeps each kernel evaluation within memory/time limits. The file is machine generated: no hand-written mathematics.
-/

public section

namespace CFSG.LeanEval.Ore.CertKitFast.Ru

set_option maxRecDepth 1000000

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pair_16 : (List.range data.K).all (fun k => !decide (16 < k) || data.pairOK 16 k) = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pair_17 : (List.range data.K).all (fun k => !decide (17 < k) || data.pairOK 17 k) = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pair_18 : (List.range data.K).all (fun k => !decide (18 < k) || data.pairOK 18 k) = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pair_19 : (List.range data.K).all (fun k => !decide (19 < k) || data.pairOK 19 k) = true := by decide +kernel


end CFSG.LeanEval.Ore.CertKitFast.Ru
