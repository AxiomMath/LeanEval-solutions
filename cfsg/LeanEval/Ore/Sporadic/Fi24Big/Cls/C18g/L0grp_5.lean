module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_200
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_201
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_202
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_203
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_204
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_205
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_206
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_207
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_208
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_209
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_210
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_211
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_212
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_213
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_214
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_215
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_216
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_217
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_218
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_219
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_220
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_221
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_222
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_223
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_224
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_225
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_226
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_227
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_228
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_229
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_230
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_231
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_232
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_233
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_234
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_235
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_236
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_237
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_238
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_239

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C18g_lv0_g5 : ∀ j, 200 ≤ j → j < 240 → (((C18g_cfg.Ts 0 C18g_cfg.E.idC).drop (j * 1002)).take 1002).all (okT C18g_cfg (C18g_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C18g_lv0_c200
  · exact C18g_lv0_c201
  · exact C18g_lv0_c202
  · exact C18g_lv0_c203
  · exact C18g_lv0_c204
  · exact C18g_lv0_c205
  · exact C18g_lv0_c206
  · exact C18g_lv0_c207
  · exact C18g_lv0_c208
  · exact C18g_lv0_c209
  · exact C18g_lv0_c210
  · exact C18g_lv0_c211
  · exact C18g_lv0_c212
  · exact C18g_lv0_c213
  · exact C18g_lv0_c214
  · exact C18g_lv0_c215
  · exact C18g_lv0_c216
  · exact C18g_lv0_c217
  · exact C18g_lv0_c218
  · exact C18g_lv0_c219
  · exact C18g_lv0_c220
  · exact C18g_lv0_c221
  · exact C18g_lv0_c222
  · exact C18g_lv0_c223
  · exact C18g_lv0_c224
  · exact C18g_lv0_c225
  · exact C18g_lv0_c226
  · exact C18g_lv0_c227
  · exact C18g_lv0_c228
  · exact C18g_lv0_c229
  · exact C18g_lv0_c230
  · exact C18g_lv0_c231
  · exact C18g_lv0_c232
  · exact C18g_lv0_c233
  · exact C18g_lv0_c234
  · exact C18g_lv0_c235
  · exact C18g_lv0_c236
  · exact C18g_lv0_c237
  · exact C18g_lv0_c238
  · exact C18g_lv0_c239

end CFSG.LeanEval.Ore.Fi24S
