module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1680
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1681
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1682
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1683
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1684
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1685
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1686
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1687
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1688
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1689
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1690
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1691
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1692
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1693
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1694
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1695
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1696
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1697
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1698
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1699
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1700
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1701
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1702
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1703
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1704
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1705
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1706
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1707
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1708
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1709
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1710
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1711
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1712
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1713
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1714
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1715
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1716
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1717
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1718
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1719

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C24d_lv0_g42 : ∀ j, 1680 ≤ j → j < 1720 → (((C24d_cfg.Ts 0 C24d_cfg.E.idC).drop (j * 154)).take 154).all (okT C24d_cfg (C24d_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C24d_lv0_c1680
  · exact C24d_lv0_c1681
  · exact C24d_lv0_c1682
  · exact C24d_lv0_c1683
  · exact C24d_lv0_c1684
  · exact C24d_lv0_c1685
  · exact C24d_lv0_c1686
  · exact C24d_lv0_c1687
  · exact C24d_lv0_c1688
  · exact C24d_lv0_c1689
  · exact C24d_lv0_c1690
  · exact C24d_lv0_c1691
  · exact C24d_lv0_c1692
  · exact C24d_lv0_c1693
  · exact C24d_lv0_c1694
  · exact C24d_lv0_c1695
  · exact C24d_lv0_c1696
  · exact C24d_lv0_c1697
  · exact C24d_lv0_c1698
  · exact C24d_lv0_c1699
  · exact C24d_lv0_c1700
  · exact C24d_lv0_c1701
  · exact C24d_lv0_c1702
  · exact C24d_lv0_c1703
  · exact C24d_lv0_c1704
  · exact C24d_lv0_c1705
  · exact C24d_lv0_c1706
  · exact C24d_lv0_c1707
  · exact C24d_lv0_c1708
  · exact C24d_lv0_c1709
  · exact C24d_lv0_c1710
  · exact C24d_lv0_c1711
  · exact C24d_lv0_c1712
  · exact C24d_lv0_c1713
  · exact C24d_lv0_c1714
  · exact C24d_lv0_c1715
  · exact C24d_lv0_c1716
  · exact C24d_lv0_c1717
  · exact C24d_lv0_c1718
  · exact C24d_lv0_c1719

end CFSG.LeanEval.Ore.Fi24S
