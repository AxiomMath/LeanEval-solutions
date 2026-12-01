module

public import LeanEval.Ore.Sporadic.Fi23.PairCnt

/-! Fi23 label-count chunk: class 76, exponent 2, points [28672, 31671) (generated) -/

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit

theorem ch_76_2_7 : chunkW (cs 76) 2 28672 2999 = 100300 := by decide +kernel

end CFSG.LeanEval.Ore.Fi23S.Asm
