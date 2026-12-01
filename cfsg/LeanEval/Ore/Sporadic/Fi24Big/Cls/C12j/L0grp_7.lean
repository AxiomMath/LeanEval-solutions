module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_280
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_281
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_282
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_283
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_284
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_285
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_286
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_287
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_288
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_289
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_290
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_291
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_292
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_293
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_294
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_295
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_296
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_297
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_298
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_299
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_300
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_301
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_302
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_303
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_304
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_305
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_306
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_307
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_308
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_309
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_310
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_311
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_312
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_313
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_314
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_315
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_316
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_317
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_318
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_319

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C12j_lv0_g7 : ∀ j, 280 ≤ j → j < 320 → (((C12j_cfg.Ts 0 C12j_cfg.E.idC).drop (j * 224)).take 224).all (okT C12j_cfg (C12j_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C12j_lv0_c280
  · exact C12j_lv0_c281
  · exact C12j_lv0_c282
  · exact C12j_lv0_c283
  · exact C12j_lv0_c284
  · exact C12j_lv0_c285
  · exact C12j_lv0_c286
  · exact C12j_lv0_c287
  · exact C12j_lv0_c288
  · exact C12j_lv0_c289
  · exact C12j_lv0_c290
  · exact C12j_lv0_c291
  · exact C12j_lv0_c292
  · exact C12j_lv0_c293
  · exact C12j_lv0_c294
  · exact C12j_lv0_c295
  · exact C12j_lv0_c296
  · exact C12j_lv0_c297
  · exact C12j_lv0_c298
  · exact C12j_lv0_c299
  · exact C12j_lv0_c300
  · exact C12j_lv0_c301
  · exact C12j_lv0_c302
  · exact C12j_lv0_c303
  · exact C12j_lv0_c304
  · exact C12j_lv0_c305
  · exact C12j_lv0_c306
  · exact C12j_lv0_c307
  · exact C12j_lv0_c308
  · exact C12j_lv0_c309
  · exact C12j_lv0_c310
  · exact C12j_lv0_c311
  · exact C12j_lv0_c312
  · exact C12j_lv0_c313
  · exact C12j_lv0_c314
  · exact C12j_lv0_c315
  · exact C12j_lv0_c316
  · exact C12j_lv0_c317
  · exact C12j_lv0_c318
  · exact C12j_lv0_c319

end CFSG.LeanEval.Ore.Fi24S
