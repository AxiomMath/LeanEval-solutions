module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1480
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1481
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1482
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1483
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1484
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1485
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1486
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1487
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1488
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1489
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1490
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1491
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1492
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1493
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1494
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1495
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1496
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1497
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1498
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1499
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1500
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1501
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1502
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1503
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1504
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1505
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1506
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1507
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1508
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1509
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1510
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1511
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1512
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1513
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1514
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1515
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1516
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1517
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1518
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1519

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C29a_lv0_g37 : ∀ j, 1480 ≤ j → j < 1520 → (((C29a_cfg.Ts 0 C29a_cfg.E.idC).drop (j * 166)).take 166).all (okT C29a_cfg (C29a_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C29a_lv0_c1480
  · exact C29a_lv0_c1481
  · exact C29a_lv0_c1482
  · exact C29a_lv0_c1483
  · exact C29a_lv0_c1484
  · exact C29a_lv0_c1485
  · exact C29a_lv0_c1486
  · exact C29a_lv0_c1487
  · exact C29a_lv0_c1488
  · exact C29a_lv0_c1489
  · exact C29a_lv0_c1490
  · exact C29a_lv0_c1491
  · exact C29a_lv0_c1492
  · exact C29a_lv0_c1493
  · exact C29a_lv0_c1494
  · exact C29a_lv0_c1495
  · exact C29a_lv0_c1496
  · exact C29a_lv0_c1497
  · exact C29a_lv0_c1498
  · exact C29a_lv0_c1499
  · exact C29a_lv0_c1500
  · exact C29a_lv0_c1501
  · exact C29a_lv0_c1502
  · exact C29a_lv0_c1503
  · exact C29a_lv0_c1504
  · exact C29a_lv0_c1505
  · exact C29a_lv0_c1506
  · exact C29a_lv0_c1507
  · exact C29a_lv0_c1508
  · exact C29a_lv0_c1509
  · exact C29a_lv0_c1510
  · exact C29a_lv0_c1511
  · exact C29a_lv0_c1512
  · exact C29a_lv0_c1513
  · exact C29a_lv0_c1514
  · exact C29a_lv0_c1515
  · exact C29a_lv0_c1516
  · exact C29a_lv0_c1517
  · exact C29a_lv0_c1518
  · exact C29a_lv0_c1519

end CFSG.LeanEval.Ore.Fi24S
