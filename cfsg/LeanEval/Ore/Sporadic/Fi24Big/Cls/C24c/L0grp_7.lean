module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_280
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_281
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_282
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_283
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_284
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_285
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_286
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_287
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_288
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_289
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_290
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_291
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_292
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_293
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_294
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_295
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_296
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_297
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_298
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_299
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_300
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_301
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_302
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_303
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_304
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_305
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_306
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_307
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_308
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_309
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_310
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_311
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_312
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_313
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_314
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_315
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_316
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_317
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_318
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_319

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C24c_lv0_g7 : ∀ j, 280 ≤ j → j < 320 → (((C24c_cfg.Ts 0 C24c_cfg.E.idC).drop (j * 588)).take 588).all (okT C24c_cfg (C24c_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C24c_lv0_c280
  · exact C24c_lv0_c281
  · exact C24c_lv0_c282
  · exact C24c_lv0_c283
  · exact C24c_lv0_c284
  · exact C24c_lv0_c285
  · exact C24c_lv0_c286
  · exact C24c_lv0_c287
  · exact C24c_lv0_c288
  · exact C24c_lv0_c289
  · exact C24c_lv0_c290
  · exact C24c_lv0_c291
  · exact C24c_lv0_c292
  · exact C24c_lv0_c293
  · exact C24c_lv0_c294
  · exact C24c_lv0_c295
  · exact C24c_lv0_c296
  · exact C24c_lv0_c297
  · exact C24c_lv0_c298
  · exact C24c_lv0_c299
  · exact C24c_lv0_c300
  · exact C24c_lv0_c301
  · exact C24c_lv0_c302
  · exact C24c_lv0_c303
  · exact C24c_lv0_c304
  · exact C24c_lv0_c305
  · exact C24c_lv0_c306
  · exact C24c_lv0_c307
  · exact C24c_lv0_c308
  · exact C24c_lv0_c309
  · exact C24c_lv0_c310
  · exact C24c_lv0_c311
  · exact C24c_lv0_c312
  · exact C24c_lv0_c313
  · exact C24c_lv0_c314
  · exact C24c_lv0_c315
  · exact C24c_lv0_c316
  · exact C24c_lv0_c317
  · exact C24c_lv0_c318
  · exact C24c_lv0_c319

end CFSG.LeanEval.Ore.Fi24S
