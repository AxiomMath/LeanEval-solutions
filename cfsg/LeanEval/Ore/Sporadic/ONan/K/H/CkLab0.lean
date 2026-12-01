module

public import LeanEval.Ore.Sporadic.ONan.K.H.Chunks
public import LeanEval.Ore.Sporadic.ONan.K.H.Words
public import LeanEval.Ore.Sporadic.ONan.K.Rep

/-! # Certificate chunk for O'Nan group O'N

One slice of the kernel-checked certificate used in the Ore argument for O'Nan group O'N (every element is a commutator, via class-partition / pair-covering data checked by `decide +kernel`; see the group's top-level file and BLUEPRINT.md). This file proves `labInvR_0`, `labInvR_1`, `labInvR_2`, `labInvR_3`: boolean checks of a fixed range of the generated certificate data; the split into small files keeps each kernel evaluation within memory/time limits. The file is machine generated: no hand-written mathematics.
-/

public section

namespace CFSG.LeanEval.Ore.CertKitFast.ONan.K.H

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem labInvR_0 : data.labInvR (57 * 0) 57 = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem labInvR_1 : data.labInvR (57 * 1) 57 = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem labInvR_2 : data.labInvR (57 * 2) 57 = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem labInvR_3 : data.labInvR (57 * 3) 57 = true := by decide +kernel


end CFSG.LeanEval.Ore.CertKitFast.ONan.K.H
