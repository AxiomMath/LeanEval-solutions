module

public import LeanEval.Ore.Sporadic.ONan.K.H.Chunks
public import LeanEval.Ore.Sporadic.ONan.K.H.Words
public import LeanEval.Ore.Sporadic.ONan.K.Rep

/-! # Certificate chunk for O'Nan group O'N

One slice of the kernel-checked certificate used in the Ore argument for O'Nan group O'N (every element is a commutator, via class-partition / pair-covering data checked by `decide +kernel`; see the group's top-level file and BLUEPRINT.md). This file proves `labInvR_4`, `labInvR_5`, `labInvR_6`, `labInvR_7`: boolean checks of a fixed range of the generated certificate data; the split into small files keeps each kernel evaluation within memory/time limits. The file is machine generated: no hand-written mathematics.
-/

public section

namespace CFSG.LeanEval.Ore.CertKitFast.ONan.K.H

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem labInvR_4 : data.labInvR (57 * 4) 57 = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem labInvR_5 : data.labInvR (57 * 5) 57 = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem labInvR_6 : data.labInvR (57 * 6) 57 = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem labInvR_7 : data.labInvR (57 * 7) 57 = true := by decide +kernel


end CFSG.LeanEval.Ore.CertKitFast.ONan.K.H
