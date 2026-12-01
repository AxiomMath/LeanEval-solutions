module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_0
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_3
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_4
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_5
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_6
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_7
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_8
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_9
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_10
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_11
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_12
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_13
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_14
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_15
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_16
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_17
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_18
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_19
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_20
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_21
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_22
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_23
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_24
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_25
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_26
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_27
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_28
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_29
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_30
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_31
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_32
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_33
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_34
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_35
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_36
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_37
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_38
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_39
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_40
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_41
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_42
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_43
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_44
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_45
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_46
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_47
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_48
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_49
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_50
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_51
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_52
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_53
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_54
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_55
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_56
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_57
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_58
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_59
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_60
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_61
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_62
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_63

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

theorem blk_57_96_0 : ∀ c, 0 ≤ c → c < 64 →
    ((((cfgP ⟨57, by decide⟩ ⟨96, by decide⟩).Ts 0 []).drop (10 * c)).take 10).all
    (fun t => (cfgP ⟨57, by decide⟩ ⟨96, by decide⟩).subT 5 0 [] t == 0) = true := by
  intro c h1 h2
  interval_cases c
  · exact sc_57_96_0
  · exact sc_57_96_1
  · exact sc_57_96_2
  · exact sc_57_96_3
  · exact sc_57_96_4
  · exact sc_57_96_5
  · exact sc_57_96_6
  · exact sc_57_96_7
  · exact sc_57_96_8
  · exact sc_57_96_9
  · exact sc_57_96_10
  · exact sc_57_96_11
  · exact sc_57_96_12
  · exact sc_57_96_13
  · exact sc_57_96_14
  · exact sc_57_96_15
  · exact sc_57_96_16
  · exact sc_57_96_17
  · exact sc_57_96_18
  · exact sc_57_96_19
  · exact sc_57_96_20
  · exact sc_57_96_21
  · exact sc_57_96_22
  · exact sc_57_96_23
  · exact sc_57_96_24
  · exact sc_57_96_25
  · exact sc_57_96_26
  · exact sc_57_96_27
  · exact sc_57_96_28
  · exact sc_57_96_29
  · exact sc_57_96_30
  · exact sc_57_96_31
  · exact sc_57_96_32
  · exact sc_57_96_33
  · exact sc_57_96_34
  · exact sc_57_96_35
  · exact sc_57_96_36
  · exact sc_57_96_37
  · exact sc_57_96_38
  · exact sc_57_96_39
  · exact sc_57_96_40
  · exact sc_57_96_41
  · exact sc_57_96_42
  · exact sc_57_96_43
  · exact sc_57_96_44
  · exact sc_57_96_45
  · exact sc_57_96_46
  · exact sc_57_96_47
  · exact sc_57_96_48
  · exact sc_57_96_49
  · exact sc_57_96_50
  · exact sc_57_96_51
  · exact sc_57_96_52
  · exact sc_57_96_53
  · exact sc_57_96_54
  · exact sc_57_96_55
  · exact sc_57_96_56
  · exact sc_57_96_57
  · exact sc_57_96_58
  · exact sc_57_96_59
  · exact sc_57_96_60
  · exact sc_57_96_61
  · exact sc_57_96_62
  · exact sc_57_96_63

end CFSG.LeanEval.Ore.Fi23S.Asm
