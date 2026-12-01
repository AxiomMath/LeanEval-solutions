module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_480
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_481
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_482
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_483
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_484
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_485
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_486
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_487
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_488
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_489
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_490
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_491
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_492
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_493
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_494
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_495
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_496
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_497
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_498
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_499
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_500
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_501
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_502
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_503
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_504
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_505
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_506
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_507
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_508
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_509
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_510
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_511

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem P105_106_scan_g12 : ∀ j, 480 ≤ j → j < 512 → (((P105_106_cfg.Ts 0 P105_106_cfg.E.idC).drop (j * 600)).take 600).all (okP P105_106_cfg) = true := by
  intro j h1 h2
  interval_cases j
  · exact P105_106_scan_c480
  · exact P105_106_scan_c481
  · exact P105_106_scan_c482
  · exact P105_106_scan_c483
  · exact P105_106_scan_c484
  · exact P105_106_scan_c485
  · exact P105_106_scan_c486
  · exact P105_106_scan_c487
  · exact P105_106_scan_c488
  · exact P105_106_scan_c489
  · exact P105_106_scan_c490
  · exact P105_106_scan_c491
  · exact P105_106_scan_c492
  · exact P105_106_scan_c493
  · exact P105_106_scan_c494
  · exact P105_106_scan_c495
  · exact P105_106_scan_c496
  · exact P105_106_scan_c497
  · exact P105_106_scan_c498
  · exact P105_106_scan_c499
  · exact P105_106_scan_c500
  · exact P105_106_scan_c501
  · exact P105_106_scan_c502
  · exact P105_106_scan_c503
  · exact P105_106_scan_c504
  · exact P105_106_scan_c505
  · exact P105_106_scan_c506
  · exact P105_106_scan_c507
  · exact P105_106_scan_c508
  · exact P105_106_scan_c509
  · exact P105_106_scan_c510
  · exact P105_106_scan_c511

end CFSG.LeanEval.Ore.Fi24S
