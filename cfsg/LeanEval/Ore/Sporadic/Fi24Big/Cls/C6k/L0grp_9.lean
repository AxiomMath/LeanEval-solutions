module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_360
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_361
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_362
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_363
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_364
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_365
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_366
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_367
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_368
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_369
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_370
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_371
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_372
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_373
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_374
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_375
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_376
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_377
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_378
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_379
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_380
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_381
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_382
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_383
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_384
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_385
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_386
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_387
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_388
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_389
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_390
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_391
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_392
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_393
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_394
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_395
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_396
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_397
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_398
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_399

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C6k_lv0_g9 : ∀ j, 360 ≤ j → j < 400 → (((C6k_cfg.Ts 0 C6k_cfg.E.idC).drop (j * 226)).take 226).all (okT C6k_cfg (C6k_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C6k_lv0_c360
  · exact C6k_lv0_c361
  · exact C6k_lv0_c362
  · exact C6k_lv0_c363
  · exact C6k_lv0_c364
  · exact C6k_lv0_c365
  · exact C6k_lv0_c366
  · exact C6k_lv0_c367
  · exact C6k_lv0_c368
  · exact C6k_lv0_c369
  · exact C6k_lv0_c370
  · exact C6k_lv0_c371
  · exact C6k_lv0_c372
  · exact C6k_lv0_c373
  · exact C6k_lv0_c374
  · exact C6k_lv0_c375
  · exact C6k_lv0_c376
  · exact C6k_lv0_c377
  · exact C6k_lv0_c378
  · exact C6k_lv0_c379
  · exact C6k_lv0_c380
  · exact C6k_lv0_c381
  · exact C6k_lv0_c382
  · exact C6k_lv0_c383
  · exact C6k_lv0_c384
  · exact C6k_lv0_c385
  · exact C6k_lv0_c386
  · exact C6k_lv0_c387
  · exact C6k_lv0_c388
  · exact C6k_lv0_c389
  · exact C6k_lv0_c390
  · exact C6k_lv0_c391
  · exact C6k_lv0_c392
  · exact C6k_lv0_c393
  · exact C6k_lv0_c394
  · exact C6k_lv0_c395
  · exact C6k_lv0_c396
  · exact C6k_lv0_c397
  · exact C6k_lv0_c398
  · exact C6k_lv0_c399

end CFSG.LeanEval.Ore.Fi24S
