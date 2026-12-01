module

public import LeanEval.Ore.Sporadic.McL.Data
public import LeanEval.Ore.Sporadic.CertKit.Decomp

/-! # Certificate chunk for McLaughlin group McL

One slice of the kernel-checked certificate used in the Ore argument for McLaughlin group McL (every element is a commutator, via class-partition / pair-covering data checked by `decide +kernel`; see the group's top-level file and BLUEPRINT.md). This file proves `pairRow_20`, `pairRow_21`: boolean checks of a fixed range of the generated certificate data; the split into small files keeps each kernel evaluation within memory/time limits. The file is machine generated: no hand-written mathematics.
-/

public section

namespace CFSG.LeanEval.Ore.CertKit.McL

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pairRow_20 : (List.range data.K).all (fun k => !decide (20 < k) || data.pairOK 20 k) = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pairRow_21 : (List.range data.K).all (fun k => !decide (21 < k) || data.pairOK 21 k) = true := by decide +kernel


end CFSG.LeanEval.Ore.CertKit.McL
