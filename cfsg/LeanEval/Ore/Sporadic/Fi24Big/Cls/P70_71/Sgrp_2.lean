module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_80
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_81
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_82
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_83
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_84
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_85
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_86
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_87
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_88
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_89
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_90
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_91
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_92
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_93
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_94
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_95
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_96
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_97
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_98
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_99
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_100
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_101
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_102
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_103
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_104
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_105
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_106
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_107
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_108
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_109
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_110
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_111
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_112
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_113
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_114
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_115
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_116
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_117
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_118
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_119

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem P70_71_scan_g2 : ∀ j, 80 ≤ j → j < 120 → (((P70_71_cfg.Ts 0 P70_71_cfg.E.idC).drop (j * 600)).take 600).all (okP P70_71_cfg) = true := by
  intro j h1 h2
  interval_cases j
  · exact P70_71_scan_c80
  · exact P70_71_scan_c81
  · exact P70_71_scan_c82
  · exact P70_71_scan_c83
  · exact P70_71_scan_c84
  · exact P70_71_scan_c85
  · exact P70_71_scan_c86
  · exact P70_71_scan_c87
  · exact P70_71_scan_c88
  · exact P70_71_scan_c89
  · exact P70_71_scan_c90
  · exact P70_71_scan_c91
  · exact P70_71_scan_c92
  · exact P70_71_scan_c93
  · exact P70_71_scan_c94
  · exact P70_71_scan_c95
  · exact P70_71_scan_c96
  · exact P70_71_scan_c97
  · exact P70_71_scan_c98
  · exact P70_71_scan_c99
  · exact P70_71_scan_c100
  · exact P70_71_scan_c101
  · exact P70_71_scan_c102
  · exact P70_71_scan_c103
  · exact P70_71_scan_c104
  · exact P70_71_scan_c105
  · exact P70_71_scan_c106
  · exact P70_71_scan_c107
  · exact P70_71_scan_c108
  · exact P70_71_scan_c109
  · exact P70_71_scan_c110
  · exact P70_71_scan_c111
  · exact P70_71_scan_c112
  · exact P70_71_scan_c113
  · exact P70_71_scan_c114
  · exact P70_71_scan_c115
  · exact P70_71_scan_c116
  · exact P70_71_scan_c117
  · exact P70_71_scan_c118
  · exact P70_71_scan_c119

end CFSG.LeanEval.Ore.Fi24S
