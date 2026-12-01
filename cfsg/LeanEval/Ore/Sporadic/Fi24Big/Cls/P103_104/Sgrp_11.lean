module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_440
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_441
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_442
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_443
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_444
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_445
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_446
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_447
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_448
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_449
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_450
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_451
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_452
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_453
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_454
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_455
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_456
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_457
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_458
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_459
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_460
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_461
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_462
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_463
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_464
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_465
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_466
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_467
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_468
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_469
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_470
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_471
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_472
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_473
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_474
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_475
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_476
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_477
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_478
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_479

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem P103_104_scan_g11 : ∀ j, 440 ≤ j → j < 480 → (((P103_104_cfg.Ts 0 P103_104_cfg.E.idC).drop (j * 600)).take 600).all (okP P103_104_cfg) = true := by
  intro j h1 h2
  interval_cases j
  · exact P103_104_scan_c440
  · exact P103_104_scan_c441
  · exact P103_104_scan_c442
  · exact P103_104_scan_c443
  · exact P103_104_scan_c444
  · exact P103_104_scan_c445
  · exact P103_104_scan_c446
  · exact P103_104_scan_c447
  · exact P103_104_scan_c448
  · exact P103_104_scan_c449
  · exact P103_104_scan_c450
  · exact P103_104_scan_c451
  · exact P103_104_scan_c452
  · exact P103_104_scan_c453
  · exact P103_104_scan_c454
  · exact P103_104_scan_c455
  · exact P103_104_scan_c456
  · exact P103_104_scan_c457
  · exact P103_104_scan_c458
  · exact P103_104_scan_c459
  · exact P103_104_scan_c460
  · exact P103_104_scan_c461
  · exact P103_104_scan_c462
  · exact P103_104_scan_c463
  · exact P103_104_scan_c464
  · exact P103_104_scan_c465
  · exact P103_104_scan_c466
  · exact P103_104_scan_c467
  · exact P103_104_scan_c468
  · exact P103_104_scan_c469
  · exact P103_104_scan_c470
  · exact P103_104_scan_c471
  · exact P103_104_scan_c472
  · exact P103_104_scan_c473
  · exact P103_104_scan_c474
  · exact P103_104_scan_c475
  · exact P103_104_scan_c476
  · exact P103_104_scan_c477
  · exact P103_104_scan_c478
  · exact P103_104_scan_c479

end CFSG.LeanEval.Ore.Fi24S
