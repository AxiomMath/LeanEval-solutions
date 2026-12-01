module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_520
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_521
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_522
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_523
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_524
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_525
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_526
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_527
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_528
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_529
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_530
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_531
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_532
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_533
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_534
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_535
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_536
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_537
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_538
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_539
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_540
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_541
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_542
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_543
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_544
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_545
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_546
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_547
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_548
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_549
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_550
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_551
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_552
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_553
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_554
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_555
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_556
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_557
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_558
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_559

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C39d_lv0_g13 : ∀ j, 520 ≤ j → j < 560 → (((C39d_cfg.Ts 0 C39d_cfg.E.idC).drop (j * 374)).take 374).all (okT C39d_cfg (C39d_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C39d_lv0_c520
  · exact C39d_lv0_c521
  · exact C39d_lv0_c522
  · exact C39d_lv0_c523
  · exact C39d_lv0_c524
  · exact C39d_lv0_c525
  · exact C39d_lv0_c526
  · exact C39d_lv0_c527
  · exact C39d_lv0_c528
  · exact C39d_lv0_c529
  · exact C39d_lv0_c530
  · exact C39d_lv0_c531
  · exact C39d_lv0_c532
  · exact C39d_lv0_c533
  · exact C39d_lv0_c534
  · exact C39d_lv0_c535
  · exact C39d_lv0_c536
  · exact C39d_lv0_c537
  · exact C39d_lv0_c538
  · exact C39d_lv0_c539
  · exact C39d_lv0_c540
  · exact C39d_lv0_c541
  · exact C39d_lv0_c542
  · exact C39d_lv0_c543
  · exact C39d_lv0_c544
  · exact C39d_lv0_c545
  · exact C39d_lv0_c546
  · exact C39d_lv0_c547
  · exact C39d_lv0_c548
  · exact C39d_lv0_c549
  · exact C39d_lv0_c550
  · exact C39d_lv0_c551
  · exact C39d_lv0_c552
  · exact C39d_lv0_c553
  · exact C39d_lv0_c554
  · exact C39d_lv0_c555
  · exact C39d_lv0_c556
  · exact C39d_lv0_c557
  · exact C39d_lv0_c558
  · exact C39d_lv0_c559

end CFSG.LeanEval.Ore.Fi24S
