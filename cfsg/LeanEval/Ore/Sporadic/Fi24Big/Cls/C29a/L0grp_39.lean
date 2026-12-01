module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1560
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1561
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1562
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1563
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1564
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1565
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1566
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1567
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1568
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1569
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1570
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1571
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1572
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1573
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1574
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1575
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1576
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1577
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1578
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1579
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1580
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1581
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1582
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1583
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1584
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1585
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1586
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1587
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1588
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1589
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1590
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1591
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1592
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1593
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1594
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1595
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1596
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1597
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1598
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1599

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C29a_lv0_g39 : ∀ j, 1560 ≤ j → j < 1600 → (((C29a_cfg.Ts 0 C29a_cfg.E.idC).drop (j * 166)).take 166).all (okT C29a_cfg (C29a_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C29a_lv0_c1560
  · exact C29a_lv0_c1561
  · exact C29a_lv0_c1562
  · exact C29a_lv0_c1563
  · exact C29a_lv0_c1564
  · exact C29a_lv0_c1565
  · exact C29a_lv0_c1566
  · exact C29a_lv0_c1567
  · exact C29a_lv0_c1568
  · exact C29a_lv0_c1569
  · exact C29a_lv0_c1570
  · exact C29a_lv0_c1571
  · exact C29a_lv0_c1572
  · exact C29a_lv0_c1573
  · exact C29a_lv0_c1574
  · exact C29a_lv0_c1575
  · exact C29a_lv0_c1576
  · exact C29a_lv0_c1577
  · exact C29a_lv0_c1578
  · exact C29a_lv0_c1579
  · exact C29a_lv0_c1580
  · exact C29a_lv0_c1581
  · exact C29a_lv0_c1582
  · exact C29a_lv0_c1583
  · exact C29a_lv0_c1584
  · exact C29a_lv0_c1585
  · exact C29a_lv0_c1586
  · exact C29a_lv0_c1587
  · exact C29a_lv0_c1588
  · exact C29a_lv0_c1589
  · exact C29a_lv0_c1590
  · exact C29a_lv0_c1591
  · exact C29a_lv0_c1592
  · exact C29a_lv0_c1593
  · exact C29a_lv0_c1594
  · exact C29a_lv0_c1595
  · exact C29a_lv0_c1596
  · exact C29a_lv0_c1597
  · exact C29a_lv0_c1598
  · exact C29a_lv0_c1599

end CFSG.LeanEval.Ore.Fi24S
