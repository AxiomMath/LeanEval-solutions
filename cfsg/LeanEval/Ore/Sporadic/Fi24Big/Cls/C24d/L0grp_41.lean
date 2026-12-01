module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1640
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1641
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1642
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1643
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1644
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1645
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1646
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1647
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1648
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1649
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1650
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1651
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1652
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1653
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1654
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1655
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1656
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1657
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1658
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1659
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1660
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1661
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1662
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1663
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1664
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1665
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1666
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1667
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1668
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1669
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1670
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1671
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1672
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1673
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1674
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1675
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1676
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1677
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1678
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1679

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C24d_lv0_g41 : ∀ j, 1640 ≤ j → j < 1680 → (((C24d_cfg.Ts 0 C24d_cfg.E.idC).drop (j * 154)).take 154).all (okT C24d_cfg (C24d_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C24d_lv0_c1640
  · exact C24d_lv0_c1641
  · exact C24d_lv0_c1642
  · exact C24d_lv0_c1643
  · exact C24d_lv0_c1644
  · exact C24d_lv0_c1645
  · exact C24d_lv0_c1646
  · exact C24d_lv0_c1647
  · exact C24d_lv0_c1648
  · exact C24d_lv0_c1649
  · exact C24d_lv0_c1650
  · exact C24d_lv0_c1651
  · exact C24d_lv0_c1652
  · exact C24d_lv0_c1653
  · exact C24d_lv0_c1654
  · exact C24d_lv0_c1655
  · exact C24d_lv0_c1656
  · exact C24d_lv0_c1657
  · exact C24d_lv0_c1658
  · exact C24d_lv0_c1659
  · exact C24d_lv0_c1660
  · exact C24d_lv0_c1661
  · exact C24d_lv0_c1662
  · exact C24d_lv0_c1663
  · exact C24d_lv0_c1664
  · exact C24d_lv0_c1665
  · exact C24d_lv0_c1666
  · exact C24d_lv0_c1667
  · exact C24d_lv0_c1668
  · exact C24d_lv0_c1669
  · exact C24d_lv0_c1670
  · exact C24d_lv0_c1671
  · exact C24d_lv0_c1672
  · exact C24d_lv0_c1673
  · exact C24d_lv0_c1674
  · exact C24d_lv0_c1675
  · exact C24d_lv0_c1676
  · exact C24d_lv0_c1677
  · exact C24d_lv0_c1678
  · exact C24d_lv0_c1679

end CFSG.LeanEval.Ore.Fi24S
