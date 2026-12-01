module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P91_92.S_120
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P91_92.S_121
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P91_92.S_122
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P91_92.S_123
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P91_92.S_124
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P91_92.S_125
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P91_92.S_126
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P91_92.S_127
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P91_92.S_128
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P91_92.S_129
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P91_92.S_130
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P91_92.S_131
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P91_92.S_132
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P91_92.S_133
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P91_92.S_134
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P91_92.S_135
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P91_92.S_136
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P91_92.S_137
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P91_92.S_138
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P91_92.S_139
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P91_92.S_140
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P91_92.S_141
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P91_92.S_142
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P91_92.S_143
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P91_92.S_144
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P91_92.S_145
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P91_92.S_146
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P91_92.S_147
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P91_92.S_148
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P91_92.S_149
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P91_92.S_150
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P91_92.S_151
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P91_92.S_152
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P91_92.S_153
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P91_92.S_154
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P91_92.S_155
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P91_92.S_156
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P91_92.S_157
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P91_92.S_158
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P91_92.S_159

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem P91_92_scan_g3 : ∀ j, 120 ≤ j → j < 160 → (((P91_92_cfg.Ts 0 P91_92_cfg.E.idC).drop (j * 1000)).take 1000).all (okP P91_92_cfg) = true := by
  intro j h1 h2
  interval_cases j
  · exact P91_92_scan_c120
  · exact P91_92_scan_c121
  · exact P91_92_scan_c122
  · exact P91_92_scan_c123
  · exact P91_92_scan_c124
  · exact P91_92_scan_c125
  · exact P91_92_scan_c126
  · exact P91_92_scan_c127
  · exact P91_92_scan_c128
  · exact P91_92_scan_c129
  · exact P91_92_scan_c130
  · exact P91_92_scan_c131
  · exact P91_92_scan_c132
  · exact P91_92_scan_c133
  · exact P91_92_scan_c134
  · exact P91_92_scan_c135
  · exact P91_92_scan_c136
  · exact P91_92_scan_c137
  · exact P91_92_scan_c138
  · exact P91_92_scan_c139
  · exact P91_92_scan_c140
  · exact P91_92_scan_c141
  · exact P91_92_scan_c142
  · exact P91_92_scan_c143
  · exact P91_92_scan_c144
  · exact P91_92_scan_c145
  · exact P91_92_scan_c146
  · exact P91_92_scan_c147
  · exact P91_92_scan_c148
  · exact P91_92_scan_c149
  · exact P91_92_scan_c150
  · exact P91_92_scan_c151
  · exact P91_92_scan_c152
  · exact P91_92_scan_c153
  · exact P91_92_scan_c154
  · exact P91_92_scan_c155
  · exact P91_92_scan_c156
  · exact P91_92_scan_c157
  · exact P91_92_scan_c158
  · exact P91_92_scan_c159

end CFSG.LeanEval.Ore.Fi24S
