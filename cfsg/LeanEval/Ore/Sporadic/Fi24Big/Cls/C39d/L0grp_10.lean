module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_400
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_401
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_402
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_403
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_404
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_405
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_406
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_407
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_408
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_409
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_410
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_411
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_412
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_413
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_414
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_415
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_416
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_417
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_418
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_419
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_420
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_421
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_422
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_423
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_424
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_425
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_426
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_427
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_428
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_429
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_430
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_431
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_432
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_433
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_434
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_435
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_436
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_437
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_438
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_439

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C39d_lv0_g10 : ∀ j, 400 ≤ j → j < 440 → (((C39d_cfg.Ts 0 C39d_cfg.E.idC).drop (j * 374)).take 374).all (okT C39d_cfg (C39d_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C39d_lv0_c400
  · exact C39d_lv0_c401
  · exact C39d_lv0_c402
  · exact C39d_lv0_c403
  · exact C39d_lv0_c404
  · exact C39d_lv0_c405
  · exact C39d_lv0_c406
  · exact C39d_lv0_c407
  · exact C39d_lv0_c408
  · exact C39d_lv0_c409
  · exact C39d_lv0_c410
  · exact C39d_lv0_c411
  · exact C39d_lv0_c412
  · exact C39d_lv0_c413
  · exact C39d_lv0_c414
  · exact C39d_lv0_c415
  · exact C39d_lv0_c416
  · exact C39d_lv0_c417
  · exact C39d_lv0_c418
  · exact C39d_lv0_c419
  · exact C39d_lv0_c420
  · exact C39d_lv0_c421
  · exact C39d_lv0_c422
  · exact C39d_lv0_c423
  · exact C39d_lv0_c424
  · exact C39d_lv0_c425
  · exact C39d_lv0_c426
  · exact C39d_lv0_c427
  · exact C39d_lv0_c428
  · exact C39d_lv0_c429
  · exact C39d_lv0_c430
  · exact C39d_lv0_c431
  · exact C39d_lv0_c432
  · exact C39d_lv0_c433
  · exact C39d_lv0_c434
  · exact C39d_lv0_c435
  · exact C39d_lv0_c436
  · exact C39d_lv0_c437
  · exact C39d_lv0_c438
  · exact C39d_lv0_c439

end CFSG.LeanEval.Ore.Fi24S
