module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1760
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1761
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1762
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1763
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1764
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1765
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1766
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1767
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1768
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1769
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1770
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1771
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1772
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1773
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1774
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1775
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1776
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1777
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1778
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1779
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1780
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1781
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1782
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1783
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1784
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1785
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1786
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1787
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1788
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1789
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1790
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1791
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1792
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1793
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1794
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1795
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1796
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1797
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1798
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1799

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C24d_lv0_g44 : ∀ j, 1760 ≤ j → j < 1800 → (((C24d_cfg.Ts 0 C24d_cfg.E.idC).drop (j * 154)).take 154).all (okT C24d_cfg (C24d_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C24d_lv0_c1760
  · exact C24d_lv0_c1761
  · exact C24d_lv0_c1762
  · exact C24d_lv0_c1763
  · exact C24d_lv0_c1764
  · exact C24d_lv0_c1765
  · exact C24d_lv0_c1766
  · exact C24d_lv0_c1767
  · exact C24d_lv0_c1768
  · exact C24d_lv0_c1769
  · exact C24d_lv0_c1770
  · exact C24d_lv0_c1771
  · exact C24d_lv0_c1772
  · exact C24d_lv0_c1773
  · exact C24d_lv0_c1774
  · exact C24d_lv0_c1775
  · exact C24d_lv0_c1776
  · exact C24d_lv0_c1777
  · exact C24d_lv0_c1778
  · exact C24d_lv0_c1779
  · exact C24d_lv0_c1780
  · exact C24d_lv0_c1781
  · exact C24d_lv0_c1782
  · exact C24d_lv0_c1783
  · exact C24d_lv0_c1784
  · exact C24d_lv0_c1785
  · exact C24d_lv0_c1786
  · exact C24d_lv0_c1787
  · exact C24d_lv0_c1788
  · exact C24d_lv0_c1789
  · exact C24d_lv0_c1790
  · exact C24d_lv0_c1791
  · exact C24d_lv0_c1792
  · exact C24d_lv0_c1793
  · exact C24d_lv0_c1794
  · exact C24d_lv0_c1795
  · exact C24d_lv0_c1796
  · exact C24d_lv0_c1797
  · exact C24d_lv0_c1798
  · exact C24d_lv0_c1799

end CFSG.LeanEval.Ore.Fi24S
