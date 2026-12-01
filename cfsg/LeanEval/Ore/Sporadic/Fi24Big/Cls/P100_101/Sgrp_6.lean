module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_240
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_241
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_242
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_243
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_244
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_245
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_246
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_247
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_248
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_249
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_250
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_251
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_252
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_253
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_254
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_255
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_256
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_257
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_258
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_259
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_260
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_261
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_262
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_263
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_264
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_265
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_266
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_267
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_268
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_269
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_270
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_271
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_272
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_273
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_274
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_275
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_276
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_277
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_278
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_279

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem P100_101_scan_g6 : ∀ j, 240 ≤ j → j < 280 → (((P100_101_cfg.Ts 0 P100_101_cfg.E.idC).drop (j * 1000)).take 1000).all (okP P100_101_cfg) = true := by
  intro j h1 h2
  interval_cases j
  · exact P100_101_scan_c240
  · exact P100_101_scan_c241
  · exact P100_101_scan_c242
  · exact P100_101_scan_c243
  · exact P100_101_scan_c244
  · exact P100_101_scan_c245
  · exact P100_101_scan_c246
  · exact P100_101_scan_c247
  · exact P100_101_scan_c248
  · exact P100_101_scan_c249
  · exact P100_101_scan_c250
  · exact P100_101_scan_c251
  · exact P100_101_scan_c252
  · exact P100_101_scan_c253
  · exact P100_101_scan_c254
  · exact P100_101_scan_c255
  · exact P100_101_scan_c256
  · exact P100_101_scan_c257
  · exact P100_101_scan_c258
  · exact P100_101_scan_c259
  · exact P100_101_scan_c260
  · exact P100_101_scan_c261
  · exact P100_101_scan_c262
  · exact P100_101_scan_c263
  · exact P100_101_scan_c264
  · exact P100_101_scan_c265
  · exact P100_101_scan_c266
  · exact P100_101_scan_c267
  · exact P100_101_scan_c268
  · exact P100_101_scan_c269
  · exact P100_101_scan_c270
  · exact P100_101_scan_c271
  · exact P100_101_scan_c272
  · exact P100_101_scan_c273
  · exact P100_101_scan_c274
  · exact P100_101_scan_c275
  · exact P100_101_scan_c276
  · exact P100_101_scan_c277
  · exact P100_101_scan_c278
  · exact P100_101_scan_c279

end CFSG.LeanEval.Ore.Fi24S
