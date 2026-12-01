module

public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_S0
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_S1
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_S2
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_S3
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_S4
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_S5
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_S6

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

/-- The restricted level-0 transversal list for the pair (58, 92) has at most 7 elements. -/
theorem len_S : ((Fi23Tab.fast.cfgR 8 F92 3 c58 c92).Ts 0 []).length ≤ 7 := by decide +kernel

/-- The restricted candidate search for the pair (58, 92) finds no solutions. -/
theorem sub_58_92 : (Fi23Tab.fast.cfgR 8 F92 3 c58 c92).sub 6 0 [] = 0 := by
  refine Cfg.sub_zero_of_chunks _ 5 0 [] 1 (by norm_num) fun j => ?_
  by_cases hj : j < 7
  · interval_cases j
    · exact ss_0
    · exact ss_1
    · exact ss_2
    · exact ss_3
    · exact ss_4
    · exact ss_5
    · exact ss_6
  · rw [chunk_nil _ _ _ (le_trans len_S (by omega))]
    rfl

end CFSG.LeanEval.Ore.Fi23S.Asm
