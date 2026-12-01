module

public import LeanEval.Ore.Sporadic.Fi23.PairCnt

/-! Fi23 label-count chunk: class 88, exponent 11, points [12288, 16384) (generated) -/

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit

theorem ch_88_11_3 : chunkW (cs 88) 11 12288 4096 = 46700000 := by decide +kernel

end CFSG.LeanEval.Ore.Fi23S.Asm
