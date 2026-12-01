module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_200
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_201
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_202
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_203
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_204
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_205
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_206
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_207
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_208
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_209
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_210
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_211
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_212
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_213
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_214
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_215
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_216
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_217
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_218
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_219
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_220
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_221
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_222
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_223
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_224
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_225
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_226
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_227
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_228
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_229
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_230
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_231
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_232
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_233
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_234
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_235
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_236
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_237
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_238
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_239

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C36bH_lv3_g5 : ∀ j, 200 ≤ j → j < 240 → (((C36bH_cfg.Ts 3 C36bH_cfg.E.idC).drop (j * 347)).take 347).all (okT C36bH_cfg (C36bH_A 3) 3) = true := by
  intro j h1 h2
  interval_cases j
  · exact C36bH_lv3_c200
  · exact C36bH_lv3_c201
  · exact C36bH_lv3_c202
  · exact C36bH_lv3_c203
  · exact C36bH_lv3_c204
  · exact C36bH_lv3_c205
  · exact C36bH_lv3_c206
  · exact C36bH_lv3_c207
  · exact C36bH_lv3_c208
  · exact C36bH_lv3_c209
  · exact C36bH_lv3_c210
  · exact C36bH_lv3_c211
  · exact C36bH_lv3_c212
  · exact C36bH_lv3_c213
  · exact C36bH_lv3_c214
  · exact C36bH_lv3_c215
  · exact C36bH_lv3_c216
  · exact C36bH_lv3_c217
  · exact C36bH_lv3_c218
  · exact C36bH_lv3_c219
  · exact C36bH_lv3_c220
  · exact C36bH_lv3_c221
  · exact C36bH_lv3_c222
  · exact C36bH_lv3_c223
  · exact C36bH_lv3_c224
  · exact C36bH_lv3_c225
  · exact C36bH_lv3_c226
  · exact C36bH_lv3_c227
  · exact C36bH_lv3_c228
  · exact C36bH_lv3_c229
  · exact C36bH_lv3_c230
  · exact C36bH_lv3_c231
  · exact C36bH_lv3_c232
  · exact C36bH_lv3_c233
  · exact C36bH_lv3_c234
  · exact C36bH_lv3_c235
  · exact C36bH_lv3_c236
  · exact C36bH_lv3_c237
  · exact C36bH_lv3_c238
  · exact C36bH_lv3_c239

end CFSG.LeanEval.Ore.Fi24S
