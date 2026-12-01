module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_33_94_0
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_33_94_1
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_33_94_2
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_33_94_3
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_33_94_4
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_33_94_5
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_33_94_6
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_33_94_7
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_33_94_8
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_33_94_9
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_33_94_10
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_33_94_11
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_33_94_12
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_33_94_13
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_33_94_14
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_33_94_15
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_33_94_16
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_33_94_17
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_33_94_18
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_33_94_19
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_33_94_20
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_33_94_21
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_33_94_22
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_33_94_23
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_33_94_24
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_33_94_25
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_33_94_26
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_33_94_27
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_33_94_28
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_33_94_29
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_33_94_30
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_33_94_31
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_33_94_32

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

theorem len_33_94 : ((cfgP ⟨33, by decide⟩ ⟨94, by decide⟩).Ts 0 []).length ≤ 33000 := by decide +kernel

theorem pair_33_94 : PairAt ⟨33, by decide⟩ ⟨94, by decide⟩ := by
  refine pairAt_of_chunks _ _ 1000 (by norm_num) fun c => ?_
  by_cases hc : c < 33
  · interval_cases c
    · exact sc_33_94_0
    · exact sc_33_94_1
    · exact sc_33_94_2
    · exact sc_33_94_3
    · exact sc_33_94_4
    · exact sc_33_94_5
    · exact sc_33_94_6
    · exact sc_33_94_7
    · exact sc_33_94_8
    · exact sc_33_94_9
    · exact sc_33_94_10
    · exact sc_33_94_11
    · exact sc_33_94_12
    · exact sc_33_94_13
    · exact sc_33_94_14
    · exact sc_33_94_15
    · exact sc_33_94_16
    · exact sc_33_94_17
    · exact sc_33_94_18
    · exact sc_33_94_19
    · exact sc_33_94_20
    · exact sc_33_94_21
    · exact sc_33_94_22
    · exact sc_33_94_23
    · exact sc_33_94_24
    · exact sc_33_94_25
    · exact sc_33_94_26
    · exact sc_33_94_27
    · exact sc_33_94_28
    · exact sc_33_94_29
    · exact sc_33_94_30
    · exact sc_33_94_31
    · exact sc_33_94_32
  · rw [chunk_nil _ _ _ (le_trans len_33_94 (Nat.mul_le_mul_left 1000 (not_lt.1 hc)))]
    rfl

end CFSG.LeanEval.Ore.Fi23S.Asm
