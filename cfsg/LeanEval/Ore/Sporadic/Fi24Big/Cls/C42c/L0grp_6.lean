module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42c.L0_240
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42c.L0_241
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42c.L0_242
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42c.L0_243
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42c.L0_244
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42c.L0_245
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42c.L0_246
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42c.L0_247
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42c.L0_248
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42c.L0_249
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42c.L0_250
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42c.L0_251
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42c.L0_252
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42c.L0_253
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42c.L0_254
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42c.L0_255
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42c.L0_256
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42c.L0_257
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42c.L0_258
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42c.L0_259
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42c.L0_260
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42c.L0_261
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42c.L0_262
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42c.L0_263
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42c.L0_264
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42c.L0_265
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42c.L0_266
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42c.L0_267
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42c.L0_268
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42c.L0_269
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42c.L0_270
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42c.L0_271
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42c.L0_272
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42c.L0_273
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42c.L0_274
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42c.L0_275
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42c.L0_276
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42c.L0_277
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42c.L0_278
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42c.L0_279

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C42c_lv0_g6 : ∀ j, 240 ≤ j → j < 280 → (((C42c_cfg.Ts 0 C42c_cfg.E.idC).drop (j * 683)).take 683).all (okT C42c_cfg (C42c_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C42c_lv0_c240
  · exact C42c_lv0_c241
  · exact C42c_lv0_c242
  · exact C42c_lv0_c243
  · exact C42c_lv0_c244
  · exact C42c_lv0_c245
  · exact C42c_lv0_c246
  · exact C42c_lv0_c247
  · exact C42c_lv0_c248
  · exact C42c_lv0_c249
  · exact C42c_lv0_c250
  · exact C42c_lv0_c251
  · exact C42c_lv0_c252
  · exact C42c_lv0_c253
  · exact C42c_lv0_c254
  · exact C42c_lv0_c255
  · exact C42c_lv0_c256
  · exact C42c_lv0_c257
  · exact C42c_lv0_c258
  · exact C42c_lv0_c259
  · exact C42c_lv0_c260
  · exact C42c_lv0_c261
  · exact C42c_lv0_c262
  · exact C42c_lv0_c263
  · exact C42c_lv0_c264
  · exact C42c_lv0_c265
  · exact C42c_lv0_c266
  · exact C42c_lv0_c267
  · exact C42c_lv0_c268
  · exact C42c_lv0_c269
  · exact C42c_lv0_c270
  · exact C42c_lv0_c271
  · exact C42c_lv0_c272
  · exact C42c_lv0_c273
  · exact C42c_lv0_c274
  · exact C42c_lv0_c275
  · exact C42c_lv0_c276
  · exact C42c_lv0_c277
  · exact C42c_lv0_c278
  · exact C42c_lv0_c279

end CFSG.LeanEval.Ore.Fi24S
