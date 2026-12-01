module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1880
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1881
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1882
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1883
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1884
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1885
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1886
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1887
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1888
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1889
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1890
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1891
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1892
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1893
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1894
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1895
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1896
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1897
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1898
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1899
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1900
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1901
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1902
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1903
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1904
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1905
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1906
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1907
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1908
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1909
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1910
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1911
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1912
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1913
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1914
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1915
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1916
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1917
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1918
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1919

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C24d_lv0_g47 : ∀ j, 1880 ≤ j → j < 1920 → (((C24d_cfg.Ts 0 C24d_cfg.E.idC).drop (j * 154)).take 154).all (okT C24d_cfg (C24d_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C24d_lv0_c1880
  · exact C24d_lv0_c1881
  · exact C24d_lv0_c1882
  · exact C24d_lv0_c1883
  · exact C24d_lv0_c1884
  · exact C24d_lv0_c1885
  · exact C24d_lv0_c1886
  · exact C24d_lv0_c1887
  · exact C24d_lv0_c1888
  · exact C24d_lv0_c1889
  · exact C24d_lv0_c1890
  · exact C24d_lv0_c1891
  · exact C24d_lv0_c1892
  · exact C24d_lv0_c1893
  · exact C24d_lv0_c1894
  · exact C24d_lv0_c1895
  · exact C24d_lv0_c1896
  · exact C24d_lv0_c1897
  · exact C24d_lv0_c1898
  · exact C24d_lv0_c1899
  · exact C24d_lv0_c1900
  · exact C24d_lv0_c1901
  · exact C24d_lv0_c1902
  · exact C24d_lv0_c1903
  · exact C24d_lv0_c1904
  · exact C24d_lv0_c1905
  · exact C24d_lv0_c1906
  · exact C24d_lv0_c1907
  · exact C24d_lv0_c1908
  · exact C24d_lv0_c1909
  · exact C24d_lv0_c1910
  · exact C24d_lv0_c1911
  · exact C24d_lv0_c1912
  · exact C24d_lv0_c1913
  · exact C24d_lv0_c1914
  · exact C24d_lv0_c1915
  · exact C24d_lv0_c1916
  · exact C24d_lv0_c1917
  · exact C24d_lv0_c1918
  · exact C24d_lv0_c1919

end CFSG.LeanEval.Ore.Fi24S
