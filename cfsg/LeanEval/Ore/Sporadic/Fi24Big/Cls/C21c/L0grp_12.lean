module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21c.L0_480
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21c.L0_481
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21c.L0_482
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21c.L0_483
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21c.L0_484
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21c.L0_485
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21c.L0_486
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21c.L0_487
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21c.L0_488
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21c.L0_489
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21c.L0_490
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21c.L0_491
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21c.L0_492
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21c.L0_493
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21c.L0_494
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21c.L0_495
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21c.L0_496
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21c.L0_497
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21c.L0_498
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21c.L0_499
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21c.L0_500
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21c.L0_501
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21c.L0_502
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21c.L0_503
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21c.L0_504
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21c.L0_505
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21c.L0_506
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21c.L0_507
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21c.L0_508
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21c.L0_509
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21c.L0_510
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21c.L0_511
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21c.L0_512
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21c.L0_513
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21c.L0_514
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21c.L0_515
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21c.L0_516
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21c.L0_517
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21c.L0_518
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21c.L0_519

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C21c_lv0_g12 : ∀ j, 480 ≤ j → j < 520 → (((C21c_cfg.Ts 0 C21c_cfg.E.idC).drop (j * 580)).take 580).all (okT C21c_cfg (C21c_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C21c_lv0_c480
  · exact C21c_lv0_c481
  · exact C21c_lv0_c482
  · exact C21c_lv0_c483
  · exact C21c_lv0_c484
  · exact C21c_lv0_c485
  · exact C21c_lv0_c486
  · exact C21c_lv0_c487
  · exact C21c_lv0_c488
  · exact C21c_lv0_c489
  · exact C21c_lv0_c490
  · exact C21c_lv0_c491
  · exact C21c_lv0_c492
  · exact C21c_lv0_c493
  · exact C21c_lv0_c494
  · exact C21c_lv0_c495
  · exact C21c_lv0_c496
  · exact C21c_lv0_c497
  · exact C21c_lv0_c498
  · exact C21c_lv0_c499
  · exact C21c_lv0_c500
  · exact C21c_lv0_c501
  · exact C21c_lv0_c502
  · exact C21c_lv0_c503
  · exact C21c_lv0_c504
  · exact C21c_lv0_c505
  · exact C21c_lv0_c506
  · exact C21c_lv0_c507
  · exact C21c_lv0_c508
  · exact C21c_lv0_c509
  · exact C21c_lv0_c510
  · exact C21c_lv0_c511
  · exact C21c_lv0_c512
  · exact C21c_lv0_c513
  · exact C21c_lv0_c514
  · exact C21c_lv0_c515
  · exact C21c_lv0_c516
  · exact C21c_lv0_c517
  · exact C21c_lv0_c518
  · exact C21c_lv0_c519

end CFSG.LeanEval.Ore.Fi24S
