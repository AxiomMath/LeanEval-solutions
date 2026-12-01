module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_360
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_361
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_362
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_363
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_364
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_365
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_366
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_367
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_368
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_369
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_370
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_371
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_372
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_373
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_374
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_375
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_376
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_377
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_378
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_379
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_380
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_381
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_382
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_383
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_384
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_385
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_386
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_387
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_388
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_389
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_390
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_391
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_392
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_393
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_394
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_395
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_396
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_397
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_398
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_399

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem P103_104_scan_g9 : ∀ j, 360 ≤ j → j < 400 → (((P103_104_cfg.Ts 0 P103_104_cfg.E.idC).drop (j * 600)).take 600).all (okP P103_104_cfg) = true := by
  intro j h1 h2
  interval_cases j
  · exact P103_104_scan_c360
  · exact P103_104_scan_c361
  · exact P103_104_scan_c362
  · exact P103_104_scan_c363
  · exact P103_104_scan_c364
  · exact P103_104_scan_c365
  · exact P103_104_scan_c366
  · exact P103_104_scan_c367
  · exact P103_104_scan_c368
  · exact P103_104_scan_c369
  · exact P103_104_scan_c370
  · exact P103_104_scan_c371
  · exact P103_104_scan_c372
  · exact P103_104_scan_c373
  · exact P103_104_scan_c374
  · exact P103_104_scan_c375
  · exact P103_104_scan_c376
  · exact P103_104_scan_c377
  · exact P103_104_scan_c378
  · exact P103_104_scan_c379
  · exact P103_104_scan_c380
  · exact P103_104_scan_c381
  · exact P103_104_scan_c382
  · exact P103_104_scan_c383
  · exact P103_104_scan_c384
  · exact P103_104_scan_c385
  · exact P103_104_scan_c386
  · exact P103_104_scan_c387
  · exact P103_104_scan_c388
  · exact P103_104_scan_c389
  · exact P103_104_scan_c390
  · exact P103_104_scan_c391
  · exact P103_104_scan_c392
  · exact P103_104_scan_c393
  · exact P103_104_scan_c394
  · exact P103_104_scan_c395
  · exact P103_104_scan_c396
  · exact P103_104_scan_c397
  · exact P103_104_scan_c398
  · exact P103_104_scan_c399

end CFSG.LeanEval.Ore.Fi24S
