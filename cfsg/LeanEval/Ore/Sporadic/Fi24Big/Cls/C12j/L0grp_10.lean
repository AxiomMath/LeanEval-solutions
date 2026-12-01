module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_400
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_401
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_402
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_403
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_404
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_405
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_406
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_407
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_408
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_409
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_410
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_411
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_412
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_413
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_414
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_415
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_416
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_417
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_418
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_419
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_420
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_421
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_422
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_423
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_424
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_425
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_426
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_427
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_428
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_429
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_430
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_431
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_432
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_433
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_434
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_435
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_436
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_437
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_438
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_439

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C12j_lv0_g10 : ∀ j, 400 ≤ j → j < 440 → (((C12j_cfg.Ts 0 C12j_cfg.E.idC).drop (j * 224)).take 224).all (okT C12j_cfg (C12j_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C12j_lv0_c400
  · exact C12j_lv0_c401
  · exact C12j_lv0_c402
  · exact C12j_lv0_c403
  · exact C12j_lv0_c404
  · exact C12j_lv0_c405
  · exact C12j_lv0_c406
  · exact C12j_lv0_c407
  · exact C12j_lv0_c408
  · exact C12j_lv0_c409
  · exact C12j_lv0_c410
  · exact C12j_lv0_c411
  · exact C12j_lv0_c412
  · exact C12j_lv0_c413
  · exact C12j_lv0_c414
  · exact C12j_lv0_c415
  · exact C12j_lv0_c416
  · exact C12j_lv0_c417
  · exact C12j_lv0_c418
  · exact C12j_lv0_c419
  · exact C12j_lv0_c420
  · exact C12j_lv0_c421
  · exact C12j_lv0_c422
  · exact C12j_lv0_c423
  · exact C12j_lv0_c424
  · exact C12j_lv0_c425
  · exact C12j_lv0_c426
  · exact C12j_lv0_c427
  · exact C12j_lv0_c428
  · exact C12j_lv0_c429
  · exact C12j_lv0_c430
  · exact C12j_lv0_c431
  · exact C12j_lv0_c432
  · exact C12j_lv0_c433
  · exact C12j_lv0_c434
  · exact C12j_lv0_c435
  · exact C12j_lv0_c436
  · exact C12j_lv0_c437
  · exact C12j_lv0_c438
  · exact C12j_lv0_c439

end CFSG.LeanEval.Ore.Fi24S
