module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_320
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_321
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_322
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_323
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_324
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_325
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_326
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_327
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_328
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_329
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_330
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_331
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_332
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_333
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_334
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_335
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_336
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_337
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_338
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_339
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_340
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_341
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_342
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_343
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_344
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_345
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_346
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_347
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_348
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_349
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_350
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_351
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_352
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_353
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_354
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_355
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_356
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_357
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_358
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_359

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C24c_lv0_g8 : ∀ j, 320 ≤ j → j < 360 → (((C24c_cfg.Ts 0 C24c_cfg.E.idC).drop (j * 588)).take 588).all (okT C24c_cfg (C24c_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C24c_lv0_c320
  · exact C24c_lv0_c321
  · exact C24c_lv0_c322
  · exact C24c_lv0_c323
  · exact C24c_lv0_c324
  · exact C24c_lv0_c325
  · exact C24c_lv0_c326
  · exact C24c_lv0_c327
  · exact C24c_lv0_c328
  · exact C24c_lv0_c329
  · exact C24c_lv0_c330
  · exact C24c_lv0_c331
  · exact C24c_lv0_c332
  · exact C24c_lv0_c333
  · exact C24c_lv0_c334
  · exact C24c_lv0_c335
  · exact C24c_lv0_c336
  · exact C24c_lv0_c337
  · exact C24c_lv0_c338
  · exact C24c_lv0_c339
  · exact C24c_lv0_c340
  · exact C24c_lv0_c341
  · exact C24c_lv0_c342
  · exact C24c_lv0_c343
  · exact C24c_lv0_c344
  · exact C24c_lv0_c345
  · exact C24c_lv0_c346
  · exact C24c_lv0_c347
  · exact C24c_lv0_c348
  · exact C24c_lv0_c349
  · exact C24c_lv0_c350
  · exact C24c_lv0_c351
  · exact C24c_lv0_c352
  · exact C24c_lv0_c353
  · exact C24c_lv0_c354
  · exact C24c_lv0_c355
  · exact C24c_lv0_c356
  · exact C24c_lv0_c357
  · exact C24c_lv0_c358
  · exact C24c_lv0_c359

end CFSG.LeanEval.Ore.Fi24S
