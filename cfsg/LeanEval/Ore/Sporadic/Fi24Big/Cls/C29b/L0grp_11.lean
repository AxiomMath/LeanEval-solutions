module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_440
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_441
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_442
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_443
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_444
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_445
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_446
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_447
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_448
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_449
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_450
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_451
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_452
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_453
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_454
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_455
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_456
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_457
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_458
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_459
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_460
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_461
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_462
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_463
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_464
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_465
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_466
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_467
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_468
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_469
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_470
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_471
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_472
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_473
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_474
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_475
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_476
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_477
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_478
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_479

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C29b_lv0_g11 : ∀ j, 440 ≤ j → j < 480 → (((C29b_cfg.Ts 0 C29b_cfg.E.idC).drop (j * 235)).take 235).all (okT C29b_cfg (C29b_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C29b_lv0_c440
  · exact C29b_lv0_c441
  · exact C29b_lv0_c442
  · exact C29b_lv0_c443
  · exact C29b_lv0_c444
  · exact C29b_lv0_c445
  · exact C29b_lv0_c446
  · exact C29b_lv0_c447
  · exact C29b_lv0_c448
  · exact C29b_lv0_c449
  · exact C29b_lv0_c450
  · exact C29b_lv0_c451
  · exact C29b_lv0_c452
  · exact C29b_lv0_c453
  · exact C29b_lv0_c454
  · exact C29b_lv0_c455
  · exact C29b_lv0_c456
  · exact C29b_lv0_c457
  · exact C29b_lv0_c458
  · exact C29b_lv0_c459
  · exact C29b_lv0_c460
  · exact C29b_lv0_c461
  · exact C29b_lv0_c462
  · exact C29b_lv0_c463
  · exact C29b_lv0_c464
  · exact C29b_lv0_c465
  · exact C29b_lv0_c466
  · exact C29b_lv0_c467
  · exact C29b_lv0_c468
  · exact C29b_lv0_c469
  · exact C29b_lv0_c470
  · exact C29b_lv0_c471
  · exact C29b_lv0_c472
  · exact C29b_lv0_c473
  · exact C29b_lv0_c474
  · exact C29b_lv0_c475
  · exact C29b_lv0_c476
  · exact C29b_lv0_c477
  · exact C29b_lv0_c478
  · exact C29b_lv0_c479

end CFSG.LeanEval.Ore.Fi24S
