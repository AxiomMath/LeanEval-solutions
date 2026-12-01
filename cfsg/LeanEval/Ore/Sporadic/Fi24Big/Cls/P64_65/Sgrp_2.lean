module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P64_65.S_80
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P64_65.S_81
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P64_65.S_82
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P64_65.S_83
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P64_65.S_84
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P64_65.S_85
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P64_65.S_86
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P64_65.S_87
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P64_65.S_88
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P64_65.S_89
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P64_65.S_90
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P64_65.S_91
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P64_65.S_92
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P64_65.S_93
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P64_65.S_94
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P64_65.S_95
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P64_65.S_96
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P64_65.S_97
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P64_65.S_98
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P64_65.S_99
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P64_65.S_100
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P64_65.S_101
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P64_65.S_102
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P64_65.S_103
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P64_65.S_104
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P64_65.S_105
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P64_65.S_106
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P64_65.S_107
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P64_65.S_108
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P64_65.S_109
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P64_65.S_110
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P64_65.S_111
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P64_65.S_112
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P64_65.S_113
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P64_65.S_114
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P64_65.S_115
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P64_65.S_116
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P64_65.S_117
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P64_65.S_118
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P64_65.S_119

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem P64_65_scan_g2 : ∀ j, 80 ≤ j → j < 120 → (((P64_65_cfg.Ts 0 P64_65_cfg.E.idC).drop (j * 600)).take 600).all (okP P64_65_cfg) = true := by
  intro j h1 h2
  interval_cases j
  · exact P64_65_scan_c80
  · exact P64_65_scan_c81
  · exact P64_65_scan_c82
  · exact P64_65_scan_c83
  · exact P64_65_scan_c84
  · exact P64_65_scan_c85
  · exact P64_65_scan_c86
  · exact P64_65_scan_c87
  · exact P64_65_scan_c88
  · exact P64_65_scan_c89
  · exact P64_65_scan_c90
  · exact P64_65_scan_c91
  · exact P64_65_scan_c92
  · exact P64_65_scan_c93
  · exact P64_65_scan_c94
  · exact P64_65_scan_c95
  · exact P64_65_scan_c96
  · exact P64_65_scan_c97
  · exact P64_65_scan_c98
  · exact P64_65_scan_c99
  · exact P64_65_scan_c100
  · exact P64_65_scan_c101
  · exact P64_65_scan_c102
  · exact P64_65_scan_c103
  · exact P64_65_scan_c104
  · exact P64_65_scan_c105
  · exact P64_65_scan_c106
  · exact P64_65_scan_c107
  · exact P64_65_scan_c108
  · exact P64_65_scan_c109
  · exact P64_65_scan_c110
  · exact P64_65_scan_c111
  · exact P64_65_scan_c112
  · exact P64_65_scan_c113
  · exact P64_65_scan_c114
  · exact P64_65_scan_c115
  · exact P64_65_scan_c116
  · exact P64_65_scan_c117
  · exact P64_65_scan_c118
  · exact P64_65_scan_c119

end CFSG.LeanEval.Ore.Fi24S
