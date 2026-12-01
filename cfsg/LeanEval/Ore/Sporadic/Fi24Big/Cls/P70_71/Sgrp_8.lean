module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_320
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_321
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_322
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_323
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_324
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_325
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_326
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_327
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_328
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_329
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_330
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_331
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_332
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_333
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_334
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_335
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_336
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_337
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_338
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_339
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_340
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_341
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_342
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_343
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_344
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_345
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_346
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_347
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_348
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_349
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_350
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_351
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_352
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_353
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_354
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_355
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_356
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_357
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_358
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.S_359

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem P70_71_scan_g8 : ∀ j, 320 ≤ j → j < 360 → (((P70_71_cfg.Ts 0 P70_71_cfg.E.idC).drop (j * 600)).take 600).all (okP P70_71_cfg) = true := by
  intro j h1 h2
  interval_cases j
  · exact P70_71_scan_c320
  · exact P70_71_scan_c321
  · exact P70_71_scan_c322
  · exact P70_71_scan_c323
  · exact P70_71_scan_c324
  · exact P70_71_scan_c325
  · exact P70_71_scan_c326
  · exact P70_71_scan_c327
  · exact P70_71_scan_c328
  · exact P70_71_scan_c329
  · exact P70_71_scan_c330
  · exact P70_71_scan_c331
  · exact P70_71_scan_c332
  · exact P70_71_scan_c333
  · exact P70_71_scan_c334
  · exact P70_71_scan_c335
  · exact P70_71_scan_c336
  · exact P70_71_scan_c337
  · exact P70_71_scan_c338
  · exact P70_71_scan_c339
  · exact P70_71_scan_c340
  · exact P70_71_scan_c341
  · exact P70_71_scan_c342
  · exact P70_71_scan_c343
  · exact P70_71_scan_c344
  · exact P70_71_scan_c345
  · exact P70_71_scan_c346
  · exact P70_71_scan_c347
  · exact P70_71_scan_c348
  · exact P70_71_scan_c349
  · exact P70_71_scan_c350
  · exact P70_71_scan_c351
  · exact P70_71_scan_c352
  · exact P70_71_scan_c353
  · exact P70_71_scan_c354
  · exact P70_71_scan_c355
  · exact P70_71_scan_c356
  · exact P70_71_scan_c357
  · exact P70_71_scan_c358
  · exact P70_71_scan_c359

end CFSG.LeanEval.Ore.Fi24S
