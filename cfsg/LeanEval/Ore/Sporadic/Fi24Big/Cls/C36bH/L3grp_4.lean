module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_160
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_161
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_162
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_163
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_164
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_165
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_166
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_167
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_168
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_169
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_170
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_171
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_172
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_173
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_174
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_175
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_176
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_177
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_178
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_179
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_180
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_181
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_182
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_183
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_184
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_185
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_186
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_187
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_188
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_189
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_190
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_191
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_192
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_193
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_194
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_195
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_196
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_197
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_198
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_199

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C36bH_lv3_g4 : ∀ j, 160 ≤ j → j < 200 → (((C36bH_cfg.Ts 3 C36bH_cfg.E.idC).drop (j * 347)).take 347).all (okT C36bH_cfg (C36bH_A 3) 3) = true := by
  intro j h1 h2
  interval_cases j
  · exact C36bH_lv3_c160
  · exact C36bH_lv3_c161
  · exact C36bH_lv3_c162
  · exact C36bH_lv3_c163
  · exact C36bH_lv3_c164
  · exact C36bH_lv3_c165
  · exact C36bH_lv3_c166
  · exact C36bH_lv3_c167
  · exact C36bH_lv3_c168
  · exact C36bH_lv3_c169
  · exact C36bH_lv3_c170
  · exact C36bH_lv3_c171
  · exact C36bH_lv3_c172
  · exact C36bH_lv3_c173
  · exact C36bH_lv3_c174
  · exact C36bH_lv3_c175
  · exact C36bH_lv3_c176
  · exact C36bH_lv3_c177
  · exact C36bH_lv3_c178
  · exact C36bH_lv3_c179
  · exact C36bH_lv3_c180
  · exact C36bH_lv3_c181
  · exact C36bH_lv3_c182
  · exact C36bH_lv3_c183
  · exact C36bH_lv3_c184
  · exact C36bH_lv3_c185
  · exact C36bH_lv3_c186
  · exact C36bH_lv3_c187
  · exact C36bH_lv3_c188
  · exact C36bH_lv3_c189
  · exact C36bH_lv3_c190
  · exact C36bH_lv3_c191
  · exact C36bH_lv3_c192
  · exact C36bH_lv3_c193
  · exact C36bH_lv3_c194
  · exact C36bH_lv3_c195
  · exact C36bH_lv3_c196
  · exact C36bH_lv3_c197
  · exact C36bH_lv3_c198
  · exact C36bH_lv3_c199

end CFSG.LeanEval.Ore.Fi24S
