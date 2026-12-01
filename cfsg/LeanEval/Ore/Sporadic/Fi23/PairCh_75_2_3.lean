module

public import LeanEval.Ore.Sporadic.Fi23.PairCnt

/-! Fi23 label-count chunk: class 75, exponent 2, points [12288, 16384) (generated) -/

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit

theorem ch_75_2_3 : chunkW (cs 75) 2 12288 4096 = 100685 := by decide +kernel

end CFSG.LeanEval.Ore.Fi23S.Asm
