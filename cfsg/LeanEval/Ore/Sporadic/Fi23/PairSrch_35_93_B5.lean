module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_320
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_321
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_322
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_323
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_324
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_325
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_326
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_327
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_328
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_329
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_330
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_331
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_332
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_333
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_334
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_335
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_336
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_337
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_338
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_339
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_340
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_341
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_342
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_343
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_344
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_345
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_346
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_347
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_348
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_349
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_350
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_351
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_352
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_353
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_354
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_355
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_356
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_357
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_358
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_359
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_360
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_361
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_362
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_363
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_364
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_365
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_366
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_367
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_368
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_369
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_370
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_371
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_372
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_373
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_374
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_375
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_376
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_377
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_378
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_379
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_380
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_381
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_382
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_383

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

theorem blk_35_93_5 : ∀ c, 320 ≤ c → c < 384 →
    ((((cfgP ⟨35, by decide⟩ ⟨93, by decide⟩).Ts 0 []).drop (10 * c)).take 10).all
    (fun t => (cfgP ⟨35, by decide⟩ ⟨93, by decide⟩).subT 5 0 [] t == 0) = true := by
  intro c h1 h2
  interval_cases c
  · exact sc_35_93_320
  · exact sc_35_93_321
  · exact sc_35_93_322
  · exact sc_35_93_323
  · exact sc_35_93_324
  · exact sc_35_93_325
  · exact sc_35_93_326
  · exact sc_35_93_327
  · exact sc_35_93_328
  · exact sc_35_93_329
  · exact sc_35_93_330
  · exact sc_35_93_331
  · exact sc_35_93_332
  · exact sc_35_93_333
  · exact sc_35_93_334
  · exact sc_35_93_335
  · exact sc_35_93_336
  · exact sc_35_93_337
  · exact sc_35_93_338
  · exact sc_35_93_339
  · exact sc_35_93_340
  · exact sc_35_93_341
  · exact sc_35_93_342
  · exact sc_35_93_343
  · exact sc_35_93_344
  · exact sc_35_93_345
  · exact sc_35_93_346
  · exact sc_35_93_347
  · exact sc_35_93_348
  · exact sc_35_93_349
  · exact sc_35_93_350
  · exact sc_35_93_351
  · exact sc_35_93_352
  · exact sc_35_93_353
  · exact sc_35_93_354
  · exact sc_35_93_355
  · exact sc_35_93_356
  · exact sc_35_93_357
  · exact sc_35_93_358
  · exact sc_35_93_359
  · exact sc_35_93_360
  · exact sc_35_93_361
  · exact sc_35_93_362
  · exact sc_35_93_363
  · exact sc_35_93_364
  · exact sc_35_93_365
  · exact sc_35_93_366
  · exact sc_35_93_367
  · exact sc_35_93_368
  · exact sc_35_93_369
  · exact sc_35_93_370
  · exact sc_35_93_371
  · exact sc_35_93_372
  · exact sc_35_93_373
  · exact sc_35_93_374
  · exact sc_35_93_375
  · exact sc_35_93_376
  · exact sc_35_93_377
  · exact sc_35_93_378
  · exact sc_35_93_379
  · exact sc_35_93_380
  · exact sc_35_93_381
  · exact sc_35_93_382
  · exact sc_35_93_383

end CFSG.LeanEval.Ore.Fi23S.Asm
