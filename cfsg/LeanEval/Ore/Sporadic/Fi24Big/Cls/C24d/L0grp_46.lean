module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1840
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1841
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1842
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1843
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1844
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1845
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1846
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1847
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1848
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1849
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1850
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1851
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1852
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1853
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1854
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1855
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1856
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1857
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1858
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1859
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1860
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1861
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1862
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1863
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1864
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1865
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1866
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1867
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1868
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1869
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1870
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1871
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1872
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1873
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1874
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1875
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1876
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1877
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1878
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1879

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C24d_lv0_g46 : ∀ j, 1840 ≤ j → j < 1880 → (((C24d_cfg.Ts 0 C24d_cfg.E.idC).drop (j * 154)).take 154).all (okT C24d_cfg (C24d_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C24d_lv0_c1840
  · exact C24d_lv0_c1841
  · exact C24d_lv0_c1842
  · exact C24d_lv0_c1843
  · exact C24d_lv0_c1844
  · exact C24d_lv0_c1845
  · exact C24d_lv0_c1846
  · exact C24d_lv0_c1847
  · exact C24d_lv0_c1848
  · exact C24d_lv0_c1849
  · exact C24d_lv0_c1850
  · exact C24d_lv0_c1851
  · exact C24d_lv0_c1852
  · exact C24d_lv0_c1853
  · exact C24d_lv0_c1854
  · exact C24d_lv0_c1855
  · exact C24d_lv0_c1856
  · exact C24d_lv0_c1857
  · exact C24d_lv0_c1858
  · exact C24d_lv0_c1859
  · exact C24d_lv0_c1860
  · exact C24d_lv0_c1861
  · exact C24d_lv0_c1862
  · exact C24d_lv0_c1863
  · exact C24d_lv0_c1864
  · exact C24d_lv0_c1865
  · exact C24d_lv0_c1866
  · exact C24d_lv0_c1867
  · exact C24d_lv0_c1868
  · exact C24d_lv0_c1869
  · exact C24d_lv0_c1870
  · exact C24d_lv0_c1871
  · exact C24d_lv0_c1872
  · exact C24d_lv0_c1873
  · exact C24d_lv0_c1874
  · exact C24d_lv0_c1875
  · exact C24d_lv0_c1876
  · exact C24d_lv0_c1877
  · exact C24d_lv0_c1878
  · exact C24d_lv0_c1879

end CFSG.LeanEval.Ore.Fi24S
