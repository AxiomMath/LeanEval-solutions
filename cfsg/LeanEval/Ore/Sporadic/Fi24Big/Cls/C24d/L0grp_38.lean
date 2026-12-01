module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1520
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1521
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1522
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1523
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1524
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1525
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1526
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1527
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1528
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1529
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1530
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1531
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1532
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1533
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1534
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1535
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1536
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1537
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1538
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1539
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1540
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1541
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1542
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1543
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1544
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1545
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1546
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1547
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1548
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1549
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1550
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1551
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1552
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1553
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1554
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1555
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1556
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1557
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1558
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1559

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C24d_lv0_g38 : ∀ j, 1520 ≤ j → j < 1560 → (((C24d_cfg.Ts 0 C24d_cfg.E.idC).drop (j * 154)).take 154).all (okT C24d_cfg (C24d_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C24d_lv0_c1520
  · exact C24d_lv0_c1521
  · exact C24d_lv0_c1522
  · exact C24d_lv0_c1523
  · exact C24d_lv0_c1524
  · exact C24d_lv0_c1525
  · exact C24d_lv0_c1526
  · exact C24d_lv0_c1527
  · exact C24d_lv0_c1528
  · exact C24d_lv0_c1529
  · exact C24d_lv0_c1530
  · exact C24d_lv0_c1531
  · exact C24d_lv0_c1532
  · exact C24d_lv0_c1533
  · exact C24d_lv0_c1534
  · exact C24d_lv0_c1535
  · exact C24d_lv0_c1536
  · exact C24d_lv0_c1537
  · exact C24d_lv0_c1538
  · exact C24d_lv0_c1539
  · exact C24d_lv0_c1540
  · exact C24d_lv0_c1541
  · exact C24d_lv0_c1542
  · exact C24d_lv0_c1543
  · exact C24d_lv0_c1544
  · exact C24d_lv0_c1545
  · exact C24d_lv0_c1546
  · exact C24d_lv0_c1547
  · exact C24d_lv0_c1548
  · exact C24d_lv0_c1549
  · exact C24d_lv0_c1550
  · exact C24d_lv0_c1551
  · exact C24d_lv0_c1552
  · exact C24d_lv0_c1553
  · exact C24d_lv0_c1554
  · exact C24d_lv0_c1555
  · exact C24d_lv0_c1556
  · exact C24d_lv0_c1557
  · exact C24d_lv0_c1558
  · exact C24d_lv0_c1559

end CFSG.LeanEval.Ore.Fi24S
