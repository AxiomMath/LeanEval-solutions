module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_160
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_161
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_162
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_163
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_164
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_165
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_166
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_167
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_168
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_169
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_170
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_171
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_172
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_173
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_174
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_175
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_176
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_177
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_178
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_179
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_180
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_181
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_182
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_183
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_184
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_185
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_186
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_187
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_188
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_189
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_190
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_191
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_192
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_193
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_194
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_195
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_196
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_197
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_198
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L0_199

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C33a_lv0_g4 : ∀ j, 160 ≤ j → j < 200 → (((C33a_cfg.Ts 0 C33a_cfg.E.idC).drop (j * 1003)).take 1003).all (okT C33a_cfg (C33a_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C33a_lv0_c160
  · exact C33a_lv0_c161
  · exact C33a_lv0_c162
  · exact C33a_lv0_c163
  · exact C33a_lv0_c164
  · exact C33a_lv0_c165
  · exact C33a_lv0_c166
  · exact C33a_lv0_c167
  · exact C33a_lv0_c168
  · exact C33a_lv0_c169
  · exact C33a_lv0_c170
  · exact C33a_lv0_c171
  · exact C33a_lv0_c172
  · exact C33a_lv0_c173
  · exact C33a_lv0_c174
  · exact C33a_lv0_c175
  · exact C33a_lv0_c176
  · exact C33a_lv0_c177
  · exact C33a_lv0_c178
  · exact C33a_lv0_c179
  · exact C33a_lv0_c180
  · exact C33a_lv0_c181
  · exact C33a_lv0_c182
  · exact C33a_lv0_c183
  · exact C33a_lv0_c184
  · exact C33a_lv0_c185
  · exact C33a_lv0_c186
  · exact C33a_lv0_c187
  · exact C33a_lv0_c188
  · exact C33a_lv0_c189
  · exact C33a_lv0_c190
  · exact C33a_lv0_c191
  · exact C33a_lv0_c192
  · exact C33a_lv0_c193
  · exact C33a_lv0_c194
  · exact C33a_lv0_c195
  · exact C33a_lv0_c196
  · exact C33a_lv0_c197
  · exact C33a_lv0_c198
  · exact C33a_lv0_c199

end CFSG.LeanEval.Ore.Fi24S
