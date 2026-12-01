module

public import LeanEval.Ore.Sporadic.Fi23.PairCnt

/-! Fi23 label-count chunk: class 83, exponent 2, points [8192, 12288) (generated) -/

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit

theorem ch_83_2_2 : chunkW (cs 83) 2 8192 4096 = 500657 := by decide +kernel

end CFSG.LeanEval.Ore.Fi23S.Asm
