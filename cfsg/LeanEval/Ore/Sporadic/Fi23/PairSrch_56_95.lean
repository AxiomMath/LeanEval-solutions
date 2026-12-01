module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_56_95_0
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_56_95_1
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_56_95_2
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_56_95_3
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_56_95_4
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_56_95_5
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_56_95_6
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_56_95_7
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_56_95_8
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_56_95_9
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_56_95_10
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_56_95_11
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_56_95_12
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_56_95_13
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_56_95_14
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_56_95_15
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_56_95_16
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_56_95_17
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_56_95_18
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_56_95_19
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_56_95_20
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_56_95_21
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_56_95_22
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_56_95_23
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_56_95_24
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_56_95_25
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_56_95_26
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_56_95_27
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_56_95_28
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_56_95_29
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_56_95_30
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_56_95_31
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_56_95_32

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

theorem len_56_95 : ((cfgP ⟨56, by decide⟩ ⟨95, by decide⟩).Ts 0 []).length ≤ 33000 := by decide +kernel

theorem pair_56_95 : PairAt ⟨56, by decide⟩ ⟨95, by decide⟩ := by
  refine pairAt_of_chunks _ _ 1000 (by norm_num) fun c => ?_
  by_cases hc : c < 33
  · interval_cases c
    · exact sc_56_95_0
    · exact sc_56_95_1
    · exact sc_56_95_2
    · exact sc_56_95_3
    · exact sc_56_95_4
    · exact sc_56_95_5
    · exact sc_56_95_6
    · exact sc_56_95_7
    · exact sc_56_95_8
    · exact sc_56_95_9
    · exact sc_56_95_10
    · exact sc_56_95_11
    · exact sc_56_95_12
    · exact sc_56_95_13
    · exact sc_56_95_14
    · exact sc_56_95_15
    · exact sc_56_95_16
    · exact sc_56_95_17
    · exact sc_56_95_18
    · exact sc_56_95_19
    · exact sc_56_95_20
    · exact sc_56_95_21
    · exact sc_56_95_22
    · exact sc_56_95_23
    · exact sc_56_95_24
    · exact sc_56_95_25
    · exact sc_56_95_26
    · exact sc_56_95_27
    · exact sc_56_95_28
    · exact sc_56_95_29
    · exact sc_56_95_30
    · exact sc_56_95_31
    · exact sc_56_95_32
  · rw [chunk_nil _ _ _ (le_trans len_56_95 (Nat.mul_le_mul_left 1000 (not_lt.1 hc)))]
    rfl

end CFSG.LeanEval.Ore.Fi23S.Asm
