module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_80
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_81
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_82
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_83
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_84
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_85
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_86
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_87
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_88
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_89
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_90
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_91
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_92
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_93
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_94
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_95
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_96
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_97
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_98
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_99
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_100
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_101
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_102
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_103
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_104
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_105
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_106
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_107
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_108
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_109
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_110
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_111
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_112
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_113
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_114
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_115
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_116
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_117
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_118
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_119

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C36bH_lv3_g2 : ∀ j, 80 ≤ j → j < 120 → (((C36bH_cfg.Ts 3 C36bH_cfg.E.idC).drop (j * 347)).take 347).all (okT C36bH_cfg (C36bH_A 3) 3) = true := by
  intro j h1 h2
  interval_cases j
  · exact C36bH_lv3_c80
  · exact C36bH_lv3_c81
  · exact C36bH_lv3_c82
  · exact C36bH_lv3_c83
  · exact C36bH_lv3_c84
  · exact C36bH_lv3_c85
  · exact C36bH_lv3_c86
  · exact C36bH_lv3_c87
  · exact C36bH_lv3_c88
  · exact C36bH_lv3_c89
  · exact C36bH_lv3_c90
  · exact C36bH_lv3_c91
  · exact C36bH_lv3_c92
  · exact C36bH_lv3_c93
  · exact C36bH_lv3_c94
  · exact C36bH_lv3_c95
  · exact C36bH_lv3_c96
  · exact C36bH_lv3_c97
  · exact C36bH_lv3_c98
  · exact C36bH_lv3_c99
  · exact C36bH_lv3_c100
  · exact C36bH_lv3_c101
  · exact C36bH_lv3_c102
  · exact C36bH_lv3_c103
  · exact C36bH_lv3_c104
  · exact C36bH_lv3_c105
  · exact C36bH_lv3_c106
  · exact C36bH_lv3_c107
  · exact C36bH_lv3_c108
  · exact C36bH_lv3_c109
  · exact C36bH_lv3_c110
  · exact C36bH_lv3_c111
  · exact C36bH_lv3_c112
  · exact C36bH_lv3_c113
  · exact C36bH_lv3_c114
  · exact C36bH_lv3_c115
  · exact C36bH_lv3_c116
  · exact C36bH_lv3_c117
  · exact C36bH_lv3_c118
  · exact C36bH_lv3_c119

end CFSG.LeanEval.Ore.Fi24S
