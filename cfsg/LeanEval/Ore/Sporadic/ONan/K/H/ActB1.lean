module

public import LeanEval.Ore.Sporadic.ONan.K.H.Pom

/-! # Certificate chunk for O'Nan group O'N

One slice of the kernel-checked certificate used in the Ore argument for O'Nan group O'N (every element is a commutator, via class-partition / pair-covering data checked by `decide +kernel`; see the group's top-level file and BLUEPRINT.md). This file proves `actB_4`, `actB_5`, `actB_6`, `actB_7`: boolean checks of a fixed range of the generated certificate data; the split into small files keeps each kernel evaluation within memory/time limits. The file is machine generated: no hand-written mathematics.
-/

public section

set_option maxRecDepth 1000000

namespace CFSG.LeanEval.Ore.ONK

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem actB_4 : Pom.actR wBd TBd (798 * 4) 798 = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem actB_5 : Pom.actR wBd TBd (798 * 5) 798 = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem actB_6 : Pom.actR wBd TBd (798 * 6) 798 = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem actB_7 : Pom.actR wBd TBd (798 * 7) 798 = true := by decide +kernel


end CFSG.LeanEval.Ore.ONK
