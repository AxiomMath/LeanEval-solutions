module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_64
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_65
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_66
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_67
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_68
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_69
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_70
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_71
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_72
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_73
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_74
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_75
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_76
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_77
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_78
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_79
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_80
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_81
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_82
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_83
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_84
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_85
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_86
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_87
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_88
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_89
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_90
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_91
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_92
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_93
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_94
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_95
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_96
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_97
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_98
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_99
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_100
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_101
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_102
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_103
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_104
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_105
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_106
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_107
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_108
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_109
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_110
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_111
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_112
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_113
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_114
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_115
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_116
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_117
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_118
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_119
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_120
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_121
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_122
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_123
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_124
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_125
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_126
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_127

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

theorem blk_57_96_1 : ∀ c, 64 ≤ c → c < 128 →
    ((((cfgP ⟨57, by decide⟩ ⟨96, by decide⟩).Ts 0 []).drop (10 * c)).take 10).all
    (fun t => (cfgP ⟨57, by decide⟩ ⟨96, by decide⟩).subT 5 0 [] t == 0) = true := by
  intro c h1 h2
  interval_cases c
  · exact sc_57_96_64
  · exact sc_57_96_65
  · exact sc_57_96_66
  · exact sc_57_96_67
  · exact sc_57_96_68
  · exact sc_57_96_69
  · exact sc_57_96_70
  · exact sc_57_96_71
  · exact sc_57_96_72
  · exact sc_57_96_73
  · exact sc_57_96_74
  · exact sc_57_96_75
  · exact sc_57_96_76
  · exact sc_57_96_77
  · exact sc_57_96_78
  · exact sc_57_96_79
  · exact sc_57_96_80
  · exact sc_57_96_81
  · exact sc_57_96_82
  · exact sc_57_96_83
  · exact sc_57_96_84
  · exact sc_57_96_85
  · exact sc_57_96_86
  · exact sc_57_96_87
  · exact sc_57_96_88
  · exact sc_57_96_89
  · exact sc_57_96_90
  · exact sc_57_96_91
  · exact sc_57_96_92
  · exact sc_57_96_93
  · exact sc_57_96_94
  · exact sc_57_96_95
  · exact sc_57_96_96
  · exact sc_57_96_97
  · exact sc_57_96_98
  · exact sc_57_96_99
  · exact sc_57_96_100
  · exact sc_57_96_101
  · exact sc_57_96_102
  · exact sc_57_96_103
  · exact sc_57_96_104
  · exact sc_57_96_105
  · exact sc_57_96_106
  · exact sc_57_96_107
  · exact sc_57_96_108
  · exact sc_57_96_109
  · exact sc_57_96_110
  · exact sc_57_96_111
  · exact sc_57_96_112
  · exact sc_57_96_113
  · exact sc_57_96_114
  · exact sc_57_96_115
  · exact sc_57_96_116
  · exact sc_57_96_117
  · exact sc_57_96_118
  · exact sc_57_96_119
  · exact sc_57_96_120
  · exact sc_57_96_121
  · exact sc_57_96_122
  · exact sc_57_96_123
  · exact sc_57_96_124
  · exact sc_57_96_125
  · exact sc_57_96_126
  · exact sc_57_96_127

end CFSG.LeanEval.Ore.Fi23S.Asm
