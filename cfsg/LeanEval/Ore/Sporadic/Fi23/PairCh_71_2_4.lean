module

public import LeanEval.Ore.Sporadic.Fi23.PairCnt

/-! Fi23 label-count chunk: class 71, exponent 2, points [16384, 20480) (generated) -/

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit

theorem ch_71_2_4 : chunkW (cs 71) 2 16384 4096 = 900674 := by decide +kernel

end CFSG.LeanEval.Ore.Fi23S.Asm
