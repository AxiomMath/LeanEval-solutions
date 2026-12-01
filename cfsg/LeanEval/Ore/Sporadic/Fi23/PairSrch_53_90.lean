module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_53_90_0
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_53_90_1
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_53_90_2
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_53_90_3
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_53_90_4
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_53_90_5
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_53_90_6
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_53_90_7
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_53_90_8
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_53_90_9
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_53_90_10
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_53_90_11
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_53_90_12
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_53_90_13
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_53_90_14
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_53_90_15
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_53_90_16
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_53_90_17
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_53_90_18
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_53_90_19
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_53_90_20
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_53_90_21
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_53_90_22
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_53_90_23
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_53_90_24
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_53_90_25
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_53_90_26
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_53_90_27
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_53_90_28
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_53_90_29
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_53_90_30
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_53_90_31
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_53_90_32

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

theorem len_53_90 : ((cfgP ⟨53, by decide⟩ ⟨90, by decide⟩).Ts 0 []).length ≤ 33000 := by decide +kernel

theorem pair_53_90 : PairAt ⟨53, by decide⟩ ⟨90, by decide⟩ := by
  refine pairAt_of_chunks _ _ 1000 (by norm_num) fun c => ?_
  by_cases hc : c < 33
  · interval_cases c
    · exact sc_53_90_0
    · exact sc_53_90_1
    · exact sc_53_90_2
    · exact sc_53_90_3
    · exact sc_53_90_4
    · exact sc_53_90_5
    · exact sc_53_90_6
    · exact sc_53_90_7
    · exact sc_53_90_8
    · exact sc_53_90_9
    · exact sc_53_90_10
    · exact sc_53_90_11
    · exact sc_53_90_12
    · exact sc_53_90_13
    · exact sc_53_90_14
    · exact sc_53_90_15
    · exact sc_53_90_16
    · exact sc_53_90_17
    · exact sc_53_90_18
    · exact sc_53_90_19
    · exact sc_53_90_20
    · exact sc_53_90_21
    · exact sc_53_90_22
    · exact sc_53_90_23
    · exact sc_53_90_24
    · exact sc_53_90_25
    · exact sc_53_90_26
    · exact sc_53_90_27
    · exact sc_53_90_28
    · exact sc_53_90_29
    · exact sc_53_90_30
    · exact sc_53_90_31
    · exact sc_53_90_32
  · rw [chunk_nil _ _ _ (le_trans len_53_90 (Nat.mul_le_mul_left 1000 (not_lt.1 hc)))]
    rfl

end CFSG.LeanEval.Ore.Fi23S.Asm
