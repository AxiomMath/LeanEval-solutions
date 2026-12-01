module

public import LeanEval.Ore.Sporadic.ONan.K.H.Data

/-! # Certificate chunk for O'Nan group O'N

One slice of the kernel-checked certificate used in the Ore argument for O'Nan group O'N (every element is a commutator, via class-partition / pair-covering data checked by `decide +kernel`; see the group's top-level file and BLUEPRINT.md). This file proves `pairRow_6`, `pairRow_14`, `pairRow_22`: boolean checks of a fixed range of the generated certificate data; the split into small files keeps each kernel evaluation within memory/time limits. The file is machine generated: no hand-written mathematics.
-/

public section

namespace CFSG.LeanEval.Ore.CertKitFast.ONan.K.H

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pairRow_6 : (List.range data.K).all (fun k => !decide (6 < k) || data.pairOK 6 k) = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pairRow_14 : (List.range data.K).all (fun k => !decide (14 < k) || data.pairOK 14 k) = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pairRow_22 : (List.range data.K).all (fun k => !decide (22 < k) || data.pairOK 22 k) = true := by decide +kernel


end CFSG.LeanEval.Ore.CertKitFast.ONan.K.H
