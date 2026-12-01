module

public import LeanEval.Ore.Sporadic.Fi23.PairCnt

/-! Fi23 label-count chunk: class 23, exponent 3, points [12288, 16384) (generated) -/

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit

theorem ch_23_3_3 : chunkW (cs 23) 3 12288 4096 = 100601 := by decide +kernel

end CFSG.LeanEval.Ore.Fi23S.Asm
