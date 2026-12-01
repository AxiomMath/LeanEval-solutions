module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_30_89_0
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_30_89_1
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_30_89_2
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_30_89_3
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_30_89_4
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_30_89_5
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_30_89_6
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_30_89_7
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_30_89_8
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_30_89_9
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_30_89_10
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_30_89_11
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_30_89_12
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_30_89_13
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_30_89_14
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_30_89_15
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_30_89_16
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_30_89_17
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_30_89_18
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_30_89_19
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_30_89_20
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_30_89_21
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_30_89_22
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_30_89_23
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_30_89_24
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_30_89_25
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_30_89_26
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_30_89_27
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_30_89_28
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_30_89_29
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_30_89_30
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_30_89_31
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_30_89_32

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

theorem len_30_89 : ((cfgP ⟨30, by decide⟩ ⟨89, by decide⟩).Ts 0 []).length ≤ 33000 := by decide +kernel

theorem pair_30_89 : PairAt ⟨30, by decide⟩ ⟨89, by decide⟩ := by
  refine pairAt_of_chunks _ _ 1000 (by norm_num) fun c => ?_
  by_cases hc : c < 33
  · interval_cases c
    · exact sc_30_89_0
    · exact sc_30_89_1
    · exact sc_30_89_2
    · exact sc_30_89_3
    · exact sc_30_89_4
    · exact sc_30_89_5
    · exact sc_30_89_6
    · exact sc_30_89_7
    · exact sc_30_89_8
    · exact sc_30_89_9
    · exact sc_30_89_10
    · exact sc_30_89_11
    · exact sc_30_89_12
    · exact sc_30_89_13
    · exact sc_30_89_14
    · exact sc_30_89_15
    · exact sc_30_89_16
    · exact sc_30_89_17
    · exact sc_30_89_18
    · exact sc_30_89_19
    · exact sc_30_89_20
    · exact sc_30_89_21
    · exact sc_30_89_22
    · exact sc_30_89_23
    · exact sc_30_89_24
    · exact sc_30_89_25
    · exact sc_30_89_26
    · exact sc_30_89_27
    · exact sc_30_89_28
    · exact sc_30_89_29
    · exact sc_30_89_30
    · exact sc_30_89_31
    · exact sc_30_89_32
  · rw [chunk_nil _ _ _ (le_trans len_30_89 (Nat.mul_le_mul_left 1000 (not_lt.1 hc)))]
    rfl

end CFSG.LeanEval.Ore.Fi23S.Asm
