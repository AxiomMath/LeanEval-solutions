module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_360
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_361
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_362
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_363
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_364
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_365
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_366
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_367
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_368
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_369
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_370
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_371
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_372
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_373
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_374
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_375
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_376
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_377
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_378
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_379
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_380
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_381
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_382
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_383
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_384
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_385
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_386
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_387
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_388
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_389
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_390
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_391
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_392
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_393
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_394
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_395
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_396
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_397
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_398
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_399

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C15b_lv0_g9 : ∀ j, 360 ≤ j → j < 400 → (((C15b_cfg.Ts 0 C15b_cfg.E.idC).drop (j * 411)).take 411).all (okT C15b_cfg (C15b_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C15b_lv0_c360
  · exact C15b_lv0_c361
  · exact C15b_lv0_c362
  · exact C15b_lv0_c363
  · exact C15b_lv0_c364
  · exact C15b_lv0_c365
  · exact C15b_lv0_c366
  · exact C15b_lv0_c367
  · exact C15b_lv0_c368
  · exact C15b_lv0_c369
  · exact C15b_lv0_c370
  · exact C15b_lv0_c371
  · exact C15b_lv0_c372
  · exact C15b_lv0_c373
  · exact C15b_lv0_c374
  · exact C15b_lv0_c375
  · exact C15b_lv0_c376
  · exact C15b_lv0_c377
  · exact C15b_lv0_c378
  · exact C15b_lv0_c379
  · exact C15b_lv0_c380
  · exact C15b_lv0_c381
  · exact C15b_lv0_c382
  · exact C15b_lv0_c383
  · exact C15b_lv0_c384
  · exact C15b_lv0_c385
  · exact C15b_lv0_c386
  · exact C15b_lv0_c387
  · exact C15b_lv0_c388
  · exact C15b_lv0_c389
  · exact C15b_lv0_c390
  · exact C15b_lv0_c391
  · exact C15b_lv0_c392
  · exact C15b_lv0_c393
  · exact C15b_lv0_c394
  · exact C15b_lv0_c395
  · exact C15b_lv0_c396
  · exact C15b_lv0_c397
  · exact C15b_lv0_c398
  · exact C15b_lv0_c399

end CFSG.LeanEval.Ore.Fi24S
