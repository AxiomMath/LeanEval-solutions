module

public import LeanEval.Ore.Sporadic.Co2.Pairs.P22_23.Data

/-! # Certificate chunk for Conway group Co₂

One slice of the kernel-checked certificate used in the Ore argument for Conway group Co₂ (every element is a commutator, via class-partition / pair-covering data checked by `decide +kernel`; see the group's top-level file and BLUEPRINT.md). This file proves `pc_2`: boolean checks of a fixed range of the generated certificate data; the split into small files keeps each kernel evaluation within memory/time limits. The file is machine generated: no hand-written mathematics.
-/

public section

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.Co2M.P22_23

open CFSG.Sporadic.SmallF2 CFSG.Sporadic.SmallF2.Native

theorem pc_2 : (List.range' 1510 (1955 - 1510)).all (fun i => gP ((Std.cd0.Ts.getD 0 []).getD i [])) = true := by decide +kernel

end CFSG.LeanEval.Ore.Co2M.P22_23
