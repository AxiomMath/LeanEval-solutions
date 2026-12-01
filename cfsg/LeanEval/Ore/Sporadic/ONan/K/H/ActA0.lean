module

public import LeanEval.Ore.Sporadic.ONan.K.H.Pom

/-! # Certificate chunk for O'Nan group O'N

One slice of the kernel-checked certificate used in the Ore argument for O'Nan group O'N (every element is a commutator, via class-partition / pair-covering data checked by `decide +kernel`; see the group's top-level file and BLUEPRINT.md). This file proves `actA_0`, `actA_1`, `actA_2`, `actA_3`: boolean checks of a fixed range of the generated certificate data; the split into small files keeps each kernel evaluation within memory/time limits. The file is machine generated: no hand-written mathematics.
-/

public section

set_option maxRecDepth 1000000

namespace CFSG.LeanEval.Ore.ONK

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem actA_0 : Pom.actR wAd TAd (798 * 0) 798 = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem actA_1 : Pom.actR wAd TAd (798 * 1) 798 = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem actA_2 : Pom.actR wAd TAd (798 * 2) 798 = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem actA_3 : Pom.actR wAd TAd (798 * 3) 798 = true := by decide +kernel


end CFSG.LeanEval.Ore.ONK
