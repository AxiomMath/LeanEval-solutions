module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_400
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_401
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_402
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_403
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_404
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_405
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_406
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_407
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_408
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_409
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_410
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_411
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_412
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_413
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_414
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_415
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_416
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_417
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_418
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_419
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_420
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_421
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_422
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_423
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_424
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_425
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_426
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_427
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_428
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_429
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_430
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_431
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_432
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_433
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_434
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_435
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_436
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_437
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_438
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_439

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem P77_78_scan_g10 : ∀ j, 400 ≤ j → j < 440 → (((P77_78_cfg.Ts 0 P77_78_cfg.E.idC).drop (j * 600)).take 600).all (okP P77_78_cfg) = true := by
  intro j h1 h2
  interval_cases j
  · exact P77_78_scan_c400
  · exact P77_78_scan_c401
  · exact P77_78_scan_c402
  · exact P77_78_scan_c403
  · exact P77_78_scan_c404
  · exact P77_78_scan_c405
  · exact P77_78_scan_c406
  · exact P77_78_scan_c407
  · exact P77_78_scan_c408
  · exact P77_78_scan_c409
  · exact P77_78_scan_c410
  · exact P77_78_scan_c411
  · exact P77_78_scan_c412
  · exact P77_78_scan_c413
  · exact P77_78_scan_c414
  · exact P77_78_scan_c415
  · exact P77_78_scan_c416
  · exact P77_78_scan_c417
  · exact P77_78_scan_c418
  · exact P77_78_scan_c419
  · exact P77_78_scan_c420
  · exact P77_78_scan_c421
  · exact P77_78_scan_c422
  · exact P77_78_scan_c423
  · exact P77_78_scan_c424
  · exact P77_78_scan_c425
  · exact P77_78_scan_c426
  · exact P77_78_scan_c427
  · exact P77_78_scan_c428
  · exact P77_78_scan_c429
  · exact P77_78_scan_c430
  · exact P77_78_scan_c431
  · exact P77_78_scan_c432
  · exact P77_78_scan_c433
  · exact P77_78_scan_c434
  · exact P77_78_scan_c435
  · exact P77_78_scan_c436
  · exact P77_78_scan_c437
  · exact P77_78_scan_c438
  · exact P77_78_scan_c439

end CFSG.LeanEval.Ore.Fi24S
