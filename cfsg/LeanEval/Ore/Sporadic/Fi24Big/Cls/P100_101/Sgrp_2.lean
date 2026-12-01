module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_80
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_81
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_82
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_83
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_84
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_85
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_86
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_87
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_88
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_89
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_90
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_91
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_92
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_93
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_94
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_95
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_96
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_97
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_98
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_99
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_100
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_101
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_102
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_103
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_104
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_105
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_106
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_107
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_108
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_109
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_110
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_111
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_112
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_113
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_114
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_115
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_116
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_117
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_118
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_119

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem P100_101_scan_g2 : ∀ j, 80 ≤ j → j < 120 → (((P100_101_cfg.Ts 0 P100_101_cfg.E.idC).drop (j * 1000)).take 1000).all (okP P100_101_cfg) = true := by
  intro j h1 h2
  interval_cases j
  · exact P100_101_scan_c80
  · exact P100_101_scan_c81
  · exact P100_101_scan_c82
  · exact P100_101_scan_c83
  · exact P100_101_scan_c84
  · exact P100_101_scan_c85
  · exact P100_101_scan_c86
  · exact P100_101_scan_c87
  · exact P100_101_scan_c88
  · exact P100_101_scan_c89
  · exact P100_101_scan_c90
  · exact P100_101_scan_c91
  · exact P100_101_scan_c92
  · exact P100_101_scan_c93
  · exact P100_101_scan_c94
  · exact P100_101_scan_c95
  · exact P100_101_scan_c96
  · exact P100_101_scan_c97
  · exact P100_101_scan_c98
  · exact P100_101_scan_c99
  · exact P100_101_scan_c100
  · exact P100_101_scan_c101
  · exact P100_101_scan_c102
  · exact P100_101_scan_c103
  · exact P100_101_scan_c104
  · exact P100_101_scan_c105
  · exact P100_101_scan_c106
  · exact P100_101_scan_c107
  · exact P100_101_scan_c108
  · exact P100_101_scan_c109
  · exact P100_101_scan_c110
  · exact P100_101_scan_c111
  · exact P100_101_scan_c112
  · exact P100_101_scan_c113
  · exact P100_101_scan_c114
  · exact P100_101_scan_c115
  · exact P100_101_scan_c116
  · exact P100_101_scan_c117
  · exact P100_101_scan_c118
  · exact P100_101_scan_c119

end CFSG.LeanEval.Ore.Fi24S
