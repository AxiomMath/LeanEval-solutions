module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1920
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1921
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1922
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1923
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1924
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1925
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1926
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1927
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1928
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1929
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1930
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1931
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1932
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1933
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1934
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1935
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1936
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1937
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1938
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1939
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1940
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1941
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1942
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1943
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1944
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1945
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1946
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1947
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1948
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1949
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1950
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1951
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1952
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1953
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1954
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1955
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1956
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1957
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1958
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1959

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C24d_lv0_g48 : ∀ j, 1920 ≤ j → j < 1960 → (((C24d_cfg.Ts 0 C24d_cfg.E.idC).drop (j * 154)).take 154).all (okT C24d_cfg (C24d_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C24d_lv0_c1920
  · exact C24d_lv0_c1921
  · exact C24d_lv0_c1922
  · exact C24d_lv0_c1923
  · exact C24d_lv0_c1924
  · exact C24d_lv0_c1925
  · exact C24d_lv0_c1926
  · exact C24d_lv0_c1927
  · exact C24d_lv0_c1928
  · exact C24d_lv0_c1929
  · exact C24d_lv0_c1930
  · exact C24d_lv0_c1931
  · exact C24d_lv0_c1932
  · exact C24d_lv0_c1933
  · exact C24d_lv0_c1934
  · exact C24d_lv0_c1935
  · exact C24d_lv0_c1936
  · exact C24d_lv0_c1937
  · exact C24d_lv0_c1938
  · exact C24d_lv0_c1939
  · exact C24d_lv0_c1940
  · exact C24d_lv0_c1941
  · exact C24d_lv0_c1942
  · exact C24d_lv0_c1943
  · exact C24d_lv0_c1944
  · exact C24d_lv0_c1945
  · exact C24d_lv0_c1946
  · exact C24d_lv0_c1947
  · exact C24d_lv0_c1948
  · exact C24d_lv0_c1949
  · exact C24d_lv0_c1950
  · exact C24d_lv0_c1951
  · exact C24d_lv0_c1952
  · exact C24d_lv0_c1953
  · exact C24d_lv0_c1954
  · exact C24d_lv0_c1955
  · exact C24d_lv0_c1956
  · exact C24d_lv0_c1957
  · exact C24d_lv0_c1958
  · exact C24d_lv0_c1959

end CFSG.LeanEval.Ore.Fi24S
