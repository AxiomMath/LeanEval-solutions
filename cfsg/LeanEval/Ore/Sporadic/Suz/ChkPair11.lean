module

public import LeanEval.Ore.Sporadic.Suz.Data
public import LeanEval.Ore.Sporadic.CertKitFast.Decomp

/-! # Certificate chunk for Suzuki group Suz

One slice of the kernel-checked certificate used in the Ore argument for Suzuki group Suz (every element is a commutator, via class-partition / pair-covering data checked by `decide +kernel`; see the group's top-level file and BLUEPRINT.md). This file proves `pair_32`, `pair_33`, `pair_34`, `pair_35`: boolean checks of a fixed range of the generated certificate data; the split into small files keeps each kernel evaluation within memory/time limits. The file is machine generated: no hand-written mathematics.
-/

public section

namespace CFSG.LeanEval.Ore.CertKitFast.Suz

set_option maxRecDepth 1000000

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pair_32 : (List.range data.K).all (fun k => !decide (32 < k) || data.pairOK 32 k) = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pair_33 : (List.range data.K).all (fun k => !decide (33 < k) || data.pairOK 33 k) = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pair_34 : (List.range data.K).all (fun k => !decide (34 < k) || data.pairOK 34 k) = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pair_35 : (List.range data.K).all (fun k => !decide (35 < k) || data.pairOK 35 k) = true := by decide +kernel


end CFSG.LeanEval.Ore.CertKitFast.Suz
