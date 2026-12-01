module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_0
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_2
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_3
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_4
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_5
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_6
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_7
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_8
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_9
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_10
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_11
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_12
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_13
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_14
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_15
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_16
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_17
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_18
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_19
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_20
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_21
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_22
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_23
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_24
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_25
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_26
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_27
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_28
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_29
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_30
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_31
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_32
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_33
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_34
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_35
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_36
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_37
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_38
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_39
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_40
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_41
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_42
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_43
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_44
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_45
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_46
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_47
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_48
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_49
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_50
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_51
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_52
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_53
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_54
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_55
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_56
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_57
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_58
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_59
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_60
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_61
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_62
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_63

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

theorem blk_35_93_0 : ∀ c, 0 ≤ c → c < 64 →
    ((((cfgP ⟨35, by decide⟩ ⟨93, by decide⟩).Ts 0 []).drop (10 * c)).take 10).all
    (fun t => (cfgP ⟨35, by decide⟩ ⟨93, by decide⟩).subT 5 0 [] t == 0) = true := by
  intro c h1 h2
  interval_cases c
  · exact sc_35_93_0
  · exact sc_35_93_1
  · exact sc_35_93_2
  · exact sc_35_93_3
  · exact sc_35_93_4
  · exact sc_35_93_5
  · exact sc_35_93_6
  · exact sc_35_93_7
  · exact sc_35_93_8
  · exact sc_35_93_9
  · exact sc_35_93_10
  · exact sc_35_93_11
  · exact sc_35_93_12
  · exact sc_35_93_13
  · exact sc_35_93_14
  · exact sc_35_93_15
  · exact sc_35_93_16
  · exact sc_35_93_17
  · exact sc_35_93_18
  · exact sc_35_93_19
  · exact sc_35_93_20
  · exact sc_35_93_21
  · exact sc_35_93_22
  · exact sc_35_93_23
  · exact sc_35_93_24
  · exact sc_35_93_25
  · exact sc_35_93_26
  · exact sc_35_93_27
  · exact sc_35_93_28
  · exact sc_35_93_29
  · exact sc_35_93_30
  · exact sc_35_93_31
  · exact sc_35_93_32
  · exact sc_35_93_33
  · exact sc_35_93_34
  · exact sc_35_93_35
  · exact sc_35_93_36
  · exact sc_35_93_37
  · exact sc_35_93_38
  · exact sc_35_93_39
  · exact sc_35_93_40
  · exact sc_35_93_41
  · exact sc_35_93_42
  · exact sc_35_93_43
  · exact sc_35_93_44
  · exact sc_35_93_45
  · exact sc_35_93_46
  · exact sc_35_93_47
  · exact sc_35_93_48
  · exact sc_35_93_49
  · exact sc_35_93_50
  · exact sc_35_93_51
  · exact sc_35_93_52
  · exact sc_35_93_53
  · exact sc_35_93_54
  · exact sc_35_93_55
  · exact sc_35_93_56
  · exact sc_35_93_57
  · exact sc_35_93_58
  · exact sc_35_93_59
  · exact sc_35_93_60
  · exact sc_35_93_61
  · exact sc_35_93_62
  · exact sc_35_93_63

end CFSG.LeanEval.Ore.Fi23S.Asm
