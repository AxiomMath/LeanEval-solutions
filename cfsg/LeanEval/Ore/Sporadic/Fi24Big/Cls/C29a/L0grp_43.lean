module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1720
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1721
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1722
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1723
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1724
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1725
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1726
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1727
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1728
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1729
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1730
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1731
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1732
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1733
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1734
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1735
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1736
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1737
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1738
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1739
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1740
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1741
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1742
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1743
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1744
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1745
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1746
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1747
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1748
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1749
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1750
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1751
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1752
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1753
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1754
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1755
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1756
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1757
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1758
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1759

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C29a_lv0_g43 : ∀ j, 1720 ≤ j → j < 1760 → (((C29a_cfg.Ts 0 C29a_cfg.E.idC).drop (j * 166)).take 166).all (okT C29a_cfg (C29a_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C29a_lv0_c1720
  · exact C29a_lv0_c1721
  · exact C29a_lv0_c1722
  · exact C29a_lv0_c1723
  · exact C29a_lv0_c1724
  · exact C29a_lv0_c1725
  · exact C29a_lv0_c1726
  · exact C29a_lv0_c1727
  · exact C29a_lv0_c1728
  · exact C29a_lv0_c1729
  · exact C29a_lv0_c1730
  · exact C29a_lv0_c1731
  · exact C29a_lv0_c1732
  · exact C29a_lv0_c1733
  · exact C29a_lv0_c1734
  · exact C29a_lv0_c1735
  · exact C29a_lv0_c1736
  · exact C29a_lv0_c1737
  · exact C29a_lv0_c1738
  · exact C29a_lv0_c1739
  · exact C29a_lv0_c1740
  · exact C29a_lv0_c1741
  · exact C29a_lv0_c1742
  · exact C29a_lv0_c1743
  · exact C29a_lv0_c1744
  · exact C29a_lv0_c1745
  · exact C29a_lv0_c1746
  · exact C29a_lv0_c1747
  · exact C29a_lv0_c1748
  · exact C29a_lv0_c1749
  · exact C29a_lv0_c1750
  · exact C29a_lv0_c1751
  · exact C29a_lv0_c1752
  · exact C29a_lv0_c1753
  · exact C29a_lv0_c1754
  · exact C29a_lv0_c1755
  · exact C29a_lv0_c1756
  · exact C29a_lv0_c1757
  · exact C29a_lv0_c1758
  · exact C29a_lv0_c1759

end CFSG.LeanEval.Ore.Fi24S
