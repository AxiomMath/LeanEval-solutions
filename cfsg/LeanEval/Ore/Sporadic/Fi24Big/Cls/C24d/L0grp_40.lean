module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1600
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1601
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1602
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1603
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1604
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1605
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1606
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1607
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1608
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1609
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1610
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1611
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1612
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1613
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1614
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1615
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1616
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1617
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1618
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1619
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1620
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1621
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1622
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1623
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1624
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1625
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1626
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1627
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1628
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1629
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1630
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1631
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1632
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1633
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1634
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1635
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1636
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1637
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1638
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1639

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C24d_lv0_g40 : ∀ j, 1600 ≤ j → j < 1640 → (((C24d_cfg.Ts 0 C24d_cfg.E.idC).drop (j * 154)).take 154).all (okT C24d_cfg (C24d_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C24d_lv0_c1600
  · exact C24d_lv0_c1601
  · exact C24d_lv0_c1602
  · exact C24d_lv0_c1603
  · exact C24d_lv0_c1604
  · exact C24d_lv0_c1605
  · exact C24d_lv0_c1606
  · exact C24d_lv0_c1607
  · exact C24d_lv0_c1608
  · exact C24d_lv0_c1609
  · exact C24d_lv0_c1610
  · exact C24d_lv0_c1611
  · exact C24d_lv0_c1612
  · exact C24d_lv0_c1613
  · exact C24d_lv0_c1614
  · exact C24d_lv0_c1615
  · exact C24d_lv0_c1616
  · exact C24d_lv0_c1617
  · exact C24d_lv0_c1618
  · exact C24d_lv0_c1619
  · exact C24d_lv0_c1620
  · exact C24d_lv0_c1621
  · exact C24d_lv0_c1622
  · exact C24d_lv0_c1623
  · exact C24d_lv0_c1624
  · exact C24d_lv0_c1625
  · exact C24d_lv0_c1626
  · exact C24d_lv0_c1627
  · exact C24d_lv0_c1628
  · exact C24d_lv0_c1629
  · exact C24d_lv0_c1630
  · exact C24d_lv0_c1631
  · exact C24d_lv0_c1632
  · exact C24d_lv0_c1633
  · exact C24d_lv0_c1634
  · exact C24d_lv0_c1635
  · exact C24d_lv0_c1636
  · exact C24d_lv0_c1637
  · exact C24d_lv0_c1638
  · exact C24d_lv0_c1639

end CFSG.LeanEval.Ore.Fi24S
