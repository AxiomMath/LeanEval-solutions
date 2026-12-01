module

public import LeanEval.Ore.Sporadic.Fi23.PairCnt

/-! Fi23 label-count chunk: class 62, exponent 11, points [16384, 20480) (generated) -/

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit

theorem ch_62_11_4 : chunkW (cs 62) 11 16384 4096 = 9003258 := by decide +kernel

end CFSG.LeanEval.Ore.Fi23S.Asm
