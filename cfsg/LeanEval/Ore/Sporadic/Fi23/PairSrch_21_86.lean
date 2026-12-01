module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_21_86_0
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_21_86_1
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_21_86_2
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_21_86_3
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_21_86_4
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_21_86_5
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_21_86_6
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_21_86_7
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_21_86_8
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_21_86_9
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_21_86_10
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_21_86_11
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_21_86_12
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_21_86_13
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_21_86_14
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_21_86_15
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_21_86_16
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_21_86_17
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_21_86_18
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_21_86_19
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_21_86_20
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_21_86_21
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_21_86_22
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_21_86_23
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_21_86_24
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_21_86_25
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_21_86_26
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_21_86_27
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_21_86_28
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_21_86_29
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_21_86_30
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_21_86_31
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_21_86_32

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

theorem len_21_86 : ((cfgP ⟨21, by decide⟩ ⟨86, by decide⟩).Ts 0 []).length ≤ 33000 := by decide +kernel

theorem pair_21_86 : PairAt ⟨21, by decide⟩ ⟨86, by decide⟩ := by
  refine pairAt_of_chunks _ _ 1000 (by norm_num) fun c => ?_
  by_cases hc : c < 33
  · interval_cases c
    · exact sc_21_86_0
    · exact sc_21_86_1
    · exact sc_21_86_2
    · exact sc_21_86_3
    · exact sc_21_86_4
    · exact sc_21_86_5
    · exact sc_21_86_6
    · exact sc_21_86_7
    · exact sc_21_86_8
    · exact sc_21_86_9
    · exact sc_21_86_10
    · exact sc_21_86_11
    · exact sc_21_86_12
    · exact sc_21_86_13
    · exact sc_21_86_14
    · exact sc_21_86_15
    · exact sc_21_86_16
    · exact sc_21_86_17
    · exact sc_21_86_18
    · exact sc_21_86_19
    · exact sc_21_86_20
    · exact sc_21_86_21
    · exact sc_21_86_22
    · exact sc_21_86_23
    · exact sc_21_86_24
    · exact sc_21_86_25
    · exact sc_21_86_26
    · exact sc_21_86_27
    · exact sc_21_86_28
    · exact sc_21_86_29
    · exact sc_21_86_30
    · exact sc_21_86_31
    · exact sc_21_86_32
  · rw [chunk_nil _ _ _ (le_trans len_21_86 (Nat.mul_le_mul_left 1000 (not_lt.1 hc)))]
    rfl

end CFSG.LeanEval.Ore.Fi23S.Asm
