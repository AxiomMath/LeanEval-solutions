module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C8c.L0_1480
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C8c.L0_1481
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C8c.L0_1482
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C8c.L0_1483
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C8c.L0_1484
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C8c.L0_1485
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C8c.L0_1486
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C8c.L0_1487
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C8c.L0_1488
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C8c.L0_1489
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C8c.L0_1490
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C8c.L0_1491
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C8c.L0_1492
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C8c.L0_1493
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C8c.L0_1494
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C8c.L0_1495
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C8c.L0_1496
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C8c.L0_1497
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C8c.L0_1498
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C8c.L0_1499
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C8c.L0_1500
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C8c.L0_1501
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C8c.L0_1502
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C8c.L0_1503
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C8c.L0_1504
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C8c.L0_1505
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C8c.L0_1506
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C8c.L0_1507
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C8c.L0_1508
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C8c.L0_1509
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C8c.L0_1510
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C8c.L0_1511

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C8c_lv0_g37 : ∀ j, 1480 ≤ j → j < 1512 → (((C8c_cfg.Ts 0 C8c_cfg.E.idC).drop (j * 203)).take 203).all (okT C8c_cfg (C8c_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C8c_lv0_c1480
  · exact C8c_lv0_c1481
  · exact C8c_lv0_c1482
  · exact C8c_lv0_c1483
  · exact C8c_lv0_c1484
  · exact C8c_lv0_c1485
  · exact C8c_lv0_c1486
  · exact C8c_lv0_c1487
  · exact C8c_lv0_c1488
  · exact C8c_lv0_c1489
  · exact C8c_lv0_c1490
  · exact C8c_lv0_c1491
  · exact C8c_lv0_c1492
  · exact C8c_lv0_c1493
  · exact C8c_lv0_c1494
  · exact C8c_lv0_c1495
  · exact C8c_lv0_c1496
  · exact C8c_lv0_c1497
  · exact C8c_lv0_c1498
  · exact C8c_lv0_c1499
  · exact C8c_lv0_c1500
  · exact C8c_lv0_c1501
  · exact C8c_lv0_c1502
  · exact C8c_lv0_c1503
  · exact C8c_lv0_c1504
  · exact C8c_lv0_c1505
  · exact C8c_lv0_c1506
  · exact C8c_lv0_c1507
  · exact C8c_lv0_c1508
  · exact C8c_lv0_c1509
  · exact C8c_lv0_c1510
  · exact C8c_lv0_c1511

end CFSG.LeanEval.Ore.Fi24S
