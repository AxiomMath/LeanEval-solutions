module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_80
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_81
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_82
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_83
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_84
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_85
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_86
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_87
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_88
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_89
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_90
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_91
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_92
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_93
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_94
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_95
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_96
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_97
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_98
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_99
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_100
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_101
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_102
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_103
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_104
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_105
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_106
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_107
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_108
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_109
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_110
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_111
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_112
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_113
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_114
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_115
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_116
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_117
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_118
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_119

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem P103_104_scan_g2 : ∀ j, 80 ≤ j → j < 120 → (((P103_104_cfg.Ts 0 P103_104_cfg.E.idC).drop (j * 600)).take 600).all (okP P103_104_cfg) = true := by
  intro j h1 h2
  interval_cases j
  · exact P103_104_scan_c80
  · exact P103_104_scan_c81
  · exact P103_104_scan_c82
  · exact P103_104_scan_c83
  · exact P103_104_scan_c84
  · exact P103_104_scan_c85
  · exact P103_104_scan_c86
  · exact P103_104_scan_c87
  · exact P103_104_scan_c88
  · exact P103_104_scan_c89
  · exact P103_104_scan_c90
  · exact P103_104_scan_c91
  · exact P103_104_scan_c92
  · exact P103_104_scan_c93
  · exact P103_104_scan_c94
  · exact P103_104_scan_c95
  · exact P103_104_scan_c96
  · exact P103_104_scan_c97
  · exact P103_104_scan_c98
  · exact P103_104_scan_c99
  · exact P103_104_scan_c100
  · exact P103_104_scan_c101
  · exact P103_104_scan_c102
  · exact P103_104_scan_c103
  · exact P103_104_scan_c104
  · exact P103_104_scan_c105
  · exact P103_104_scan_c106
  · exact P103_104_scan_c107
  · exact P103_104_scan_c108
  · exact P103_104_scan_c109
  · exact P103_104_scan_c110
  · exact P103_104_scan_c111
  · exact P103_104_scan_c112
  · exact P103_104_scan_c113
  · exact P103_104_scan_c114
  · exact P103_104_scan_c115
  · exact P103_104_scan_c116
  · exact P103_104_scan_c117
  · exact P103_104_scan_c118
  · exact P103_104_scan_c119

end CFSG.LeanEval.Ore.Fi24S
