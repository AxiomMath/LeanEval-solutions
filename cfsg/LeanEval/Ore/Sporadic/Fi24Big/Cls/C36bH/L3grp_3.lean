module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_120
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_121
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_122
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_123
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_124
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_125
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_126
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_127
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_128
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_129
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_130
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_131
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_132
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_133
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_134
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_135
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_136
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_137
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_138
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_139
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_140
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_141
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_142
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_143
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_144
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_145
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_146
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_147
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_148
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_149
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_150
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_151
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_152
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_153
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_154
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_155
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_156
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_157
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_158
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_159

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C36bH_lv3_g3 : ∀ j, 120 ≤ j → j < 160 → (((C36bH_cfg.Ts 3 C36bH_cfg.E.idC).drop (j * 347)).take 347).all (okT C36bH_cfg (C36bH_A 3) 3) = true := by
  intro j h1 h2
  interval_cases j
  · exact C36bH_lv3_c120
  · exact C36bH_lv3_c121
  · exact C36bH_lv3_c122
  · exact C36bH_lv3_c123
  · exact C36bH_lv3_c124
  · exact C36bH_lv3_c125
  · exact C36bH_lv3_c126
  · exact C36bH_lv3_c127
  · exact C36bH_lv3_c128
  · exact C36bH_lv3_c129
  · exact C36bH_lv3_c130
  · exact C36bH_lv3_c131
  · exact C36bH_lv3_c132
  · exact C36bH_lv3_c133
  · exact C36bH_lv3_c134
  · exact C36bH_lv3_c135
  · exact C36bH_lv3_c136
  · exact C36bH_lv3_c137
  · exact C36bH_lv3_c138
  · exact C36bH_lv3_c139
  · exact C36bH_lv3_c140
  · exact C36bH_lv3_c141
  · exact C36bH_lv3_c142
  · exact C36bH_lv3_c143
  · exact C36bH_lv3_c144
  · exact C36bH_lv3_c145
  · exact C36bH_lv3_c146
  · exact C36bH_lv3_c147
  · exact C36bH_lv3_c148
  · exact C36bH_lv3_c149
  · exact C36bH_lv3_c150
  · exact C36bH_lv3_c151
  · exact C36bH_lv3_c152
  · exact C36bH_lv3_c153
  · exact C36bH_lv3_c154
  · exact C36bH_lv3_c155
  · exact C36bH_lv3_c156
  · exact C36bH_lv3_c157
  · exact C36bH_lv3_c158
  · exact C36bH_lv3_c159

end CFSG.LeanEval.Ore.Fi24S
