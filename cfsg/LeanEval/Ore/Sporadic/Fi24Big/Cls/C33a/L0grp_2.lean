module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_80
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_81
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_82
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_83
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_84
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_85
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_86
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_87
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_88
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_89
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_90
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_91
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_92
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_93
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_94
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_95
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_96
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_97
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_98
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_99
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_100
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_101
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_102
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_103
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_104
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_105
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_106
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_107
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_108
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_109
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_110
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_111
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_112
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_113
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_114
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_115
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_116
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_117
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_118
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_119

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C33a_lv0_g2 : ∀ j, 80 ≤ j → j < 120 → (((C33a_cfg.Ts 0 C33a_cfg.E.idC).drop (j * 1003)).take 1003).all (okT C33a_cfg (C33a_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C33a_lv0_c80
  · exact C33a_lv0_c81
  · exact C33a_lv0_c82
  · exact C33a_lv0_c83
  · exact C33a_lv0_c84
  · exact C33a_lv0_c85
  · exact C33a_lv0_c86
  · exact C33a_lv0_c87
  · exact C33a_lv0_c88
  · exact C33a_lv0_c89
  · exact C33a_lv0_c90
  · exact C33a_lv0_c91
  · exact C33a_lv0_c92
  · exact C33a_lv0_c93
  · exact C33a_lv0_c94
  · exact C33a_lv0_c95
  · exact C33a_lv0_c96
  · exact C33a_lv0_c97
  · exact C33a_lv0_c98
  · exact C33a_lv0_c99
  · exact C33a_lv0_c100
  · exact C33a_lv0_c101
  · exact C33a_lv0_c102
  · exact C33a_lv0_c103
  · exact C33a_lv0_c104
  · exact C33a_lv0_c105
  · exact C33a_lv0_c106
  · exact C33a_lv0_c107
  · exact C33a_lv0_c108
  · exact C33a_lv0_c109
  · exact C33a_lv0_c110
  · exact C33a_lv0_c111
  · exact C33a_lv0_c112
  · exact C33a_lv0_c113
  · exact C33a_lv0_c114
  · exact C33a_lv0_c115
  · exact C33a_lv0_c116
  · exact C33a_lv0_c117
  · exact C33a_lv0_c118
  · exact C33a_lv0_c119

end CFSG.LeanEval.Ore.Fi24S
