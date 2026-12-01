module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_320
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_321
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_322
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_323
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_324
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_325
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_326
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_327
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_328
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_329
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_330
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_331
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_332
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_333
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_334
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_335
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_336
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_337
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_338
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_339
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_340
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_341
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_342
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_343
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_344
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_345
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_346
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_347
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_348
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_349
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_350
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_351
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_352
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_353
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_354
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_355
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_356
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_357
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_358
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_359
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_360
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_361
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_362
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_363
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_364
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_365
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_366
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_367
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_368
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_369
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_370
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_371
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_372
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_373
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_374
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_375
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_376
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_377
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_378
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_379
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_380
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_381
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_382
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_383

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

theorem blk_57_96_5 : ∀ c, 320 ≤ c → c < 384 →
    ((((cfgP ⟨57, by decide⟩ ⟨96, by decide⟩).Ts 0 []).drop (10 * c)).take 10).all
    (fun t => (cfgP ⟨57, by decide⟩ ⟨96, by decide⟩).subT 5 0 [] t == 0) = true := by
  intro c h1 h2
  interval_cases c
  · exact sc_57_96_320
  · exact sc_57_96_321
  · exact sc_57_96_322
  · exact sc_57_96_323
  · exact sc_57_96_324
  · exact sc_57_96_325
  · exact sc_57_96_326
  · exact sc_57_96_327
  · exact sc_57_96_328
  · exact sc_57_96_329
  · exact sc_57_96_330
  · exact sc_57_96_331
  · exact sc_57_96_332
  · exact sc_57_96_333
  · exact sc_57_96_334
  · exact sc_57_96_335
  · exact sc_57_96_336
  · exact sc_57_96_337
  · exact sc_57_96_338
  · exact sc_57_96_339
  · exact sc_57_96_340
  · exact sc_57_96_341
  · exact sc_57_96_342
  · exact sc_57_96_343
  · exact sc_57_96_344
  · exact sc_57_96_345
  · exact sc_57_96_346
  · exact sc_57_96_347
  · exact sc_57_96_348
  · exact sc_57_96_349
  · exact sc_57_96_350
  · exact sc_57_96_351
  · exact sc_57_96_352
  · exact sc_57_96_353
  · exact sc_57_96_354
  · exact sc_57_96_355
  · exact sc_57_96_356
  · exact sc_57_96_357
  · exact sc_57_96_358
  · exact sc_57_96_359
  · exact sc_57_96_360
  · exact sc_57_96_361
  · exact sc_57_96_362
  · exact sc_57_96_363
  · exact sc_57_96_364
  · exact sc_57_96_365
  · exact sc_57_96_366
  · exact sc_57_96_367
  · exact sc_57_96_368
  · exact sc_57_96_369
  · exact sc_57_96_370
  · exact sc_57_96_371
  · exact sc_57_96_372
  · exact sc_57_96_373
  · exact sc_57_96_374
  · exact sc_57_96_375
  · exact sc_57_96_376
  · exact sc_57_96_377
  · exact sc_57_96_378
  · exact sc_57_96_379
  · exact sc_57_96_380
  · exact sc_57_96_381
  · exact sc_57_96_382
  · exact sc_57_96_383

end CFSG.LeanEval.Ore.Fi23S.Asm
