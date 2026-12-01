module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1800
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1801
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1802
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1803
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1804
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1805
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1806
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1807
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1808
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1809
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1810
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1811
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1812
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1813
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1814
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1815
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1816
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1817
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1818
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1819
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1820
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1821
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1822
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1823
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1824
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1825
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1826
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1827
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1828
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1829
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1830
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1831
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1832
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1833
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1834
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1835
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1836
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1837
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1838
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1839

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C29a_lv0_g45 : ∀ j, 1800 ≤ j → j < 1840 → (((C29a_cfg.Ts 0 C29a_cfg.E.idC).drop (j * 166)).take 166).all (okT C29a_cfg (C29a_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C29a_lv0_c1800
  · exact C29a_lv0_c1801
  · exact C29a_lv0_c1802
  · exact C29a_lv0_c1803
  · exact C29a_lv0_c1804
  · exact C29a_lv0_c1805
  · exact C29a_lv0_c1806
  · exact C29a_lv0_c1807
  · exact C29a_lv0_c1808
  · exact C29a_lv0_c1809
  · exact C29a_lv0_c1810
  · exact C29a_lv0_c1811
  · exact C29a_lv0_c1812
  · exact C29a_lv0_c1813
  · exact C29a_lv0_c1814
  · exact C29a_lv0_c1815
  · exact C29a_lv0_c1816
  · exact C29a_lv0_c1817
  · exact C29a_lv0_c1818
  · exact C29a_lv0_c1819
  · exact C29a_lv0_c1820
  · exact C29a_lv0_c1821
  · exact C29a_lv0_c1822
  · exact C29a_lv0_c1823
  · exact C29a_lv0_c1824
  · exact C29a_lv0_c1825
  · exact C29a_lv0_c1826
  · exact C29a_lv0_c1827
  · exact C29a_lv0_c1828
  · exact C29a_lv0_c1829
  · exact C29a_lv0_c1830
  · exact C29a_lv0_c1831
  · exact C29a_lv0_c1832
  · exact C29a_lv0_c1833
  · exact C29a_lv0_c1834
  · exact C29a_lv0_c1835
  · exact C29a_lv0_c1836
  · exact C29a_lv0_c1837
  · exact C29a_lv0_c1838
  · exact C29a_lv0_c1839

end CFSG.LeanEval.Ore.Fi24S
