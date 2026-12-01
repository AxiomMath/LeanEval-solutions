module

public import LeanEval.Ore.Sporadic.McL.Data
public import LeanEval.Ore.Sporadic.CertKit.Decomp

/-! # Certificate chunk for McLaughlin group McL

One slice of the kernel-checked certificate used in the Ore argument for McLaughlin group McL (every element is a commutator, via class-partition / pair-covering data checked by `decide +kernel`; see the group's top-level file and BLUEPRINT.md). This file proves `pairRow_16`, `pairRow_17`, `pairRow_18`, `pairRow_19`: boolean checks of a fixed range of the generated certificate data; the split into small files keeps each kernel evaluation within memory/time limits. The file is machine generated: no hand-written mathematics.
-/

public section

namespace CFSG.LeanEval.Ore.CertKit.McL

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pairRow_16 : (List.range data.K).all (fun k => !decide (16 < k) || data.pairOK 16 k) = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pairRow_17 : (List.range data.K).all (fun k => !decide (17 < k) || data.pairOK 17 k) = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pairRow_18 : (List.range data.K).all (fun k => !decide (18 < k) || data.pairOK 18 k) = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pairRow_19 : (List.range data.K).all (fun k => !decide (19 < k) || data.pairOK 19 k) = true := by decide +kernel


end CFSG.LeanEval.Ore.CertKit.McL
