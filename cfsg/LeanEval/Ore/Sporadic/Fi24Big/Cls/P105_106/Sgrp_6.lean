module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_240
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_241
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_242
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_243
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_244
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_245
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_246
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_247
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_248
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_249
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_250
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_251
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_252
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_253
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_254
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_255
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_256
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_257
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_258
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_259
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_260
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_261
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_262
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_263
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_264
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_265
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_266
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_267
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_268
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_269
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_270
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_271
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_272
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_273
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_274
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_275
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_276
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_277
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_278
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_279

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem P105_106_scan_g6 : ∀ j, 240 ≤ j → j < 280 → (((P105_106_cfg.Ts 0 P105_106_cfg.E.idC).drop (j * 600)).take 600).all (okP P105_106_cfg) = true := by
  intro j h1 h2
  interval_cases j
  · exact P105_106_scan_c240
  · exact P105_106_scan_c241
  · exact P105_106_scan_c242
  · exact P105_106_scan_c243
  · exact P105_106_scan_c244
  · exact P105_106_scan_c245
  · exact P105_106_scan_c246
  · exact P105_106_scan_c247
  · exact P105_106_scan_c248
  · exact P105_106_scan_c249
  · exact P105_106_scan_c250
  · exact P105_106_scan_c251
  · exact P105_106_scan_c252
  · exact P105_106_scan_c253
  · exact P105_106_scan_c254
  · exact P105_106_scan_c255
  · exact P105_106_scan_c256
  · exact P105_106_scan_c257
  · exact P105_106_scan_c258
  · exact P105_106_scan_c259
  · exact P105_106_scan_c260
  · exact P105_106_scan_c261
  · exact P105_106_scan_c262
  · exact P105_106_scan_c263
  · exact P105_106_scan_c264
  · exact P105_106_scan_c265
  · exact P105_106_scan_c266
  · exact P105_106_scan_c267
  · exact P105_106_scan_c268
  · exact P105_106_scan_c269
  · exact P105_106_scan_c270
  · exact P105_106_scan_c271
  · exact P105_106_scan_c272
  · exact P105_106_scan_c273
  · exact P105_106_scan_c274
  · exact P105_106_scan_c275
  · exact P105_106_scan_c276
  · exact P105_106_scan_c277
  · exact P105_106_scan_c278
  · exact P105_106_scan_c279

end CFSG.LeanEval.Ore.Fi24S
