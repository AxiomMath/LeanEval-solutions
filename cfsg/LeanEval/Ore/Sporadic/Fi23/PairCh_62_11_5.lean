module

public import LeanEval.Ore.Sporadic.Fi23.PairCnt

/-! Fi23 label-count chunk: class 62, exponent 11, points [20480, 24576) (generated) -/

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit

theorem ch_62_11_5 : chunkW (cs 62) 11 20480 4096 = 9203314 := by decide +kernel

end CFSG.LeanEval.Ore.Fi23S.Asm
