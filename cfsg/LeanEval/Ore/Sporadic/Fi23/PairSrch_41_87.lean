module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_41_87_0
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_41_87_1
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_41_87_2
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_41_87_3
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_41_87_4
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_41_87_5
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_41_87_6
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_41_87_7
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_41_87_8
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_41_87_9
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_41_87_10
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_41_87_11
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_41_87_12
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_41_87_13
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_41_87_14
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_41_87_15
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_41_87_16
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_41_87_17
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_41_87_18
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_41_87_19
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_41_87_20
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_41_87_21
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_41_87_22
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_41_87_23
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_41_87_24
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_41_87_25
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_41_87_26
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_41_87_27
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_41_87_28
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_41_87_29
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_41_87_30
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_41_87_31
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_41_87_32

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

theorem len_41_87 : ((cfgP ⟨41, by decide⟩ ⟨87, by decide⟩).Ts 0 []).length ≤ 33000 := by decide +kernel

theorem pair_41_87 : PairAt ⟨41, by decide⟩ ⟨87, by decide⟩ := by
  refine pairAt_of_chunks _ _ 1000 (by norm_num) fun c => ?_
  by_cases hc : c < 33
  · interval_cases c
    · exact sc_41_87_0
    · exact sc_41_87_1
    · exact sc_41_87_2
    · exact sc_41_87_3
    · exact sc_41_87_4
    · exact sc_41_87_5
    · exact sc_41_87_6
    · exact sc_41_87_7
    · exact sc_41_87_8
    · exact sc_41_87_9
    · exact sc_41_87_10
    · exact sc_41_87_11
    · exact sc_41_87_12
    · exact sc_41_87_13
    · exact sc_41_87_14
    · exact sc_41_87_15
    · exact sc_41_87_16
    · exact sc_41_87_17
    · exact sc_41_87_18
    · exact sc_41_87_19
    · exact sc_41_87_20
    · exact sc_41_87_21
    · exact sc_41_87_22
    · exact sc_41_87_23
    · exact sc_41_87_24
    · exact sc_41_87_25
    · exact sc_41_87_26
    · exact sc_41_87_27
    · exact sc_41_87_28
    · exact sc_41_87_29
    · exact sc_41_87_30
    · exact sc_41_87_31
    · exact sc_41_87_32
  · rw [chunk_nil _ _ _ (le_trans len_41_87 (Nat.mul_le_mul_left 1000 (not_lt.1 hc)))]
    rfl

end CFSG.LeanEval.Ore.Fi23S.Asm
