module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_43_88_0
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_43_88_1
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_43_88_2
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_43_88_3
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_43_88_4
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_43_88_5
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_43_88_6
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_43_88_7
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_43_88_8
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_43_88_9
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_43_88_10
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_43_88_11
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_43_88_12
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_43_88_13
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_43_88_14
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_43_88_15
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_43_88_16
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_43_88_17
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_43_88_18
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_43_88_19
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_43_88_20
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_43_88_21
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_43_88_22
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_43_88_23
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_43_88_24
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_43_88_25
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_43_88_26
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_43_88_27
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_43_88_28
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_43_88_29
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_43_88_30
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_43_88_31
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_43_88_32

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

theorem len_43_88 : ((cfgP ⟨43, by decide⟩ ⟨88, by decide⟩).Ts 0 []).length ≤ 33000 := by decide +kernel

theorem pair_43_88 : PairAt ⟨43, by decide⟩ ⟨88, by decide⟩ := by
  refine pairAt_of_chunks _ _ 1000 (by norm_num) fun c => ?_
  by_cases hc : c < 33
  · interval_cases c
    · exact sc_43_88_0
    · exact sc_43_88_1
    · exact sc_43_88_2
    · exact sc_43_88_3
    · exact sc_43_88_4
    · exact sc_43_88_5
    · exact sc_43_88_6
    · exact sc_43_88_7
    · exact sc_43_88_8
    · exact sc_43_88_9
    · exact sc_43_88_10
    · exact sc_43_88_11
    · exact sc_43_88_12
    · exact sc_43_88_13
    · exact sc_43_88_14
    · exact sc_43_88_15
    · exact sc_43_88_16
    · exact sc_43_88_17
    · exact sc_43_88_18
    · exact sc_43_88_19
    · exact sc_43_88_20
    · exact sc_43_88_21
    · exact sc_43_88_22
    · exact sc_43_88_23
    · exact sc_43_88_24
    · exact sc_43_88_25
    · exact sc_43_88_26
    · exact sc_43_88_27
    · exact sc_43_88_28
    · exact sc_43_88_29
    · exact sc_43_88_30
    · exact sc_43_88_31
    · exact sc_43_88_32
  · rw [chunk_nil _ _ _ (le_trans len_43_88 (Nat.mul_le_mul_left 1000 (not_lt.1 hc)))]
    rfl

end CFSG.LeanEval.Ore.Fi23S.Asm
