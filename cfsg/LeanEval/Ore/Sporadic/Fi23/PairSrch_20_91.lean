module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_20_91_0
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_20_91_1
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_20_91_2
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_20_91_3
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_20_91_4
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_20_91_5
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_20_91_6
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_20_91_7
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_20_91_8
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_20_91_9
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_20_91_10
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_20_91_11
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_20_91_12
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_20_91_13
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_20_91_14
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_20_91_15
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_20_91_16
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_20_91_17
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_20_91_18
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_20_91_19
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_20_91_20
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_20_91_21
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_20_91_22
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_20_91_23
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_20_91_24
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_20_91_25
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_20_91_26
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_20_91_27
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_20_91_28
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_20_91_29
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_20_91_30
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_20_91_31
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_20_91_32

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

theorem len_20_91 : ((cfgP ⟨20, by decide⟩ ⟨91, by decide⟩).Ts 0 []).length ≤ 33000 := by decide +kernel

theorem pair_20_91 : PairAt ⟨20, by decide⟩ ⟨91, by decide⟩ := by
  refine pairAt_of_chunks _ _ 1000 (by norm_num) fun c => ?_
  by_cases hc : c < 33
  · interval_cases c
    · exact sc_20_91_0
    · exact sc_20_91_1
    · exact sc_20_91_2
    · exact sc_20_91_3
    · exact sc_20_91_4
    · exact sc_20_91_5
    · exact sc_20_91_6
    · exact sc_20_91_7
    · exact sc_20_91_8
    · exact sc_20_91_9
    · exact sc_20_91_10
    · exact sc_20_91_11
    · exact sc_20_91_12
    · exact sc_20_91_13
    · exact sc_20_91_14
    · exact sc_20_91_15
    · exact sc_20_91_16
    · exact sc_20_91_17
    · exact sc_20_91_18
    · exact sc_20_91_19
    · exact sc_20_91_20
    · exact sc_20_91_21
    · exact sc_20_91_22
    · exact sc_20_91_23
    · exact sc_20_91_24
    · exact sc_20_91_25
    · exact sc_20_91_26
    · exact sc_20_91_27
    · exact sc_20_91_28
    · exact sc_20_91_29
    · exact sc_20_91_30
    · exact sc_20_91_31
    · exact sc_20_91_32
  · rw [chunk_nil _ _ _ (le_trans len_20_91 (Nat.mul_le_mul_left 1000 (not_lt.1 hc)))]
    rfl

end CFSG.LeanEval.Ore.Fi23S.Asm
