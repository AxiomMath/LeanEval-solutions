module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_64
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_65
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_66
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_67
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_68
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_69
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_70
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_71
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_72
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_73
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_74
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_75
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_76
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_77
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_78
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_79
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_80
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_81
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_82
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_83
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_84
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_85
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_86
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_87
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_88
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_89
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_90
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_91
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_92
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_93
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_94
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_95
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_96
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_97
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_98
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_99
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_100
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_101
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_102
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_103
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_104
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_105
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_106
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_107
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_108
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_109
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_110
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_111
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_112
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_113
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_114
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_115
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_116
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_117
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_118
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_119
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_120
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_121
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_122
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_123
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_124
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_125
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_126
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_127

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

theorem blk_35_93_1 : ∀ c, 64 ≤ c → c < 128 →
    ((((cfgP ⟨35, by decide⟩ ⟨93, by decide⟩).Ts 0 []).drop (10 * c)).take 10).all
    (fun t => (cfgP ⟨35, by decide⟩ ⟨93, by decide⟩).subT 5 0 [] t == 0) = true := by
  intro c h1 h2
  interval_cases c
  · exact sc_35_93_64
  · exact sc_35_93_65
  · exact sc_35_93_66
  · exact sc_35_93_67
  · exact sc_35_93_68
  · exact sc_35_93_69
  · exact sc_35_93_70
  · exact sc_35_93_71
  · exact sc_35_93_72
  · exact sc_35_93_73
  · exact sc_35_93_74
  · exact sc_35_93_75
  · exact sc_35_93_76
  · exact sc_35_93_77
  · exact sc_35_93_78
  · exact sc_35_93_79
  · exact sc_35_93_80
  · exact sc_35_93_81
  · exact sc_35_93_82
  · exact sc_35_93_83
  · exact sc_35_93_84
  · exact sc_35_93_85
  · exact sc_35_93_86
  · exact sc_35_93_87
  · exact sc_35_93_88
  · exact sc_35_93_89
  · exact sc_35_93_90
  · exact sc_35_93_91
  · exact sc_35_93_92
  · exact sc_35_93_93
  · exact sc_35_93_94
  · exact sc_35_93_95
  · exact sc_35_93_96
  · exact sc_35_93_97
  · exact sc_35_93_98
  · exact sc_35_93_99
  · exact sc_35_93_100
  · exact sc_35_93_101
  · exact sc_35_93_102
  · exact sc_35_93_103
  · exact sc_35_93_104
  · exact sc_35_93_105
  · exact sc_35_93_106
  · exact sc_35_93_107
  · exact sc_35_93_108
  · exact sc_35_93_109
  · exact sc_35_93_110
  · exact sc_35_93_111
  · exact sc_35_93_112
  · exact sc_35_93_113
  · exact sc_35_93_114
  · exact sc_35_93_115
  · exact sc_35_93_116
  · exact sc_35_93_117
  · exact sc_35_93_118
  · exact sc_35_93_119
  · exact sc_35_93_120
  · exact sc_35_93_121
  · exact sc_35_93_122
  · exact sc_35_93_123
  · exact sc_35_93_124
  · exact sc_35_93_125
  · exact sc_35_93_126
  · exact sc_35_93_127

end CFSG.LeanEval.Ore.Fi23S.Asm
