module

public import LeanEval.Ore.Sporadic.Fi23.PairCnt

/-! Fi23 label-count chunk: class 43, exponent 11, points [24576, 28672) (generated) -/

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit

theorem ch_43_11_6 : chunkW (cs 43) 11 24576 4096 = 43500000 := by decide +kernel

end CFSG.LeanEval.Ore.Fi23S.Asm
