module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_120
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_121
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_122
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_123
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_124
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_125
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_126
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_127
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_128
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_129
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_130
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_131
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_132
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_133
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_134
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_135
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_136
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_137
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_138
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_139
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_140
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_141
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_142
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_143
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_144
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_145
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_146
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_147
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_148
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_149
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_150
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_151
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_152
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_153
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_154
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_155
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_156
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_157
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_158
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_159

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C18g_lv0_g3 : ∀ j, 120 ≤ j → j < 160 → (((C18g_cfg.Ts 0 C18g_cfg.E.idC).drop (j * 1002)).take 1002).all (okT C18g_cfg (C18g_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C18g_lv0_c120
  · exact C18g_lv0_c121
  · exact C18g_lv0_c122
  · exact C18g_lv0_c123
  · exact C18g_lv0_c124
  · exact C18g_lv0_c125
  · exact C18g_lv0_c126
  · exact C18g_lv0_c127
  · exact C18g_lv0_c128
  · exact C18g_lv0_c129
  · exact C18g_lv0_c130
  · exact C18g_lv0_c131
  · exact C18g_lv0_c132
  · exact C18g_lv0_c133
  · exact C18g_lv0_c134
  · exact C18g_lv0_c135
  · exact C18g_lv0_c136
  · exact C18g_lv0_c137
  · exact C18g_lv0_c138
  · exact C18g_lv0_c139
  · exact C18g_lv0_c140
  · exact C18g_lv0_c141
  · exact C18g_lv0_c142
  · exact C18g_lv0_c143
  · exact C18g_lv0_c144
  · exact C18g_lv0_c145
  · exact C18g_lv0_c146
  · exact C18g_lv0_c147
  · exact C18g_lv0_c148
  · exact C18g_lv0_c149
  · exact C18g_lv0_c150
  · exact C18g_lv0_c151
  · exact C18g_lv0_c152
  · exact C18g_lv0_c153
  · exact C18g_lv0_c154
  · exact C18g_lv0_c155
  · exact C18g_lv0_c156
  · exact C18g_lv0_c157
  · exact C18g_lv0_c158
  · exact C18g_lv0_c159

end CFSG.LeanEval.Ore.Fi24S
