module

public import LeanEval.Ore.Sporadic.ONan.K.H.Data

/-! # Certificate chunk for O'Nan group O'N

One slice of the kernel-checked certificate used in the Ore argument for O'Nan group O'N (every element is a commutator, via class-partition / pair-covering data checked by `decide +kernel`; see the group's top-level file and BLUEPRINT.md). This file proves `pairRow_0`, `pairRow_8`, `pairRow_16`: boolean checks of a fixed range of the generated certificate data; the split into small files keeps each kernel evaluation within memory/time limits. The file is machine generated: no hand-written mathematics.
-/

public section

namespace CFSG.LeanEval.Ore.CertKitFast.ONan.K.H

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pairRow_0 : (List.range data.K).all (fun k => !decide (0 < k) || data.pairOK 0 k) = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pairRow_8 : (List.range data.K).all (fun k => !decide (8 < k) || data.pairOK 8 k) = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pairRow_16 : (List.range data.K).all (fun k => !decide (16 < k) || data.pairOK 16 k) = true := by decide +kernel


end CFSG.LeanEval.Ore.CertKitFast.ONan.K.H
