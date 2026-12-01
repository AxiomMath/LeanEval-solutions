module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1960
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1961
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1962
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1963
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1964
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1965
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1966
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1967
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1968
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1969
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1970
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1971
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1972
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1973
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1974
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1975
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1976
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1977
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1978
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1979
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1980
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1981
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1982
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1983
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1984
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1985
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1986
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1987
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1988
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1989
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1990
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1991
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1992
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1993

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C24d_lv0_g49 : ∀ j, 1960 ≤ j → j < 1994 → (((C24d_cfg.Ts 0 C24d_cfg.E.idC).drop (j * 154)).take 154).all (okT C24d_cfg (C24d_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C24d_lv0_c1960
  · exact C24d_lv0_c1961
  · exact C24d_lv0_c1962
  · exact C24d_lv0_c1963
  · exact C24d_lv0_c1964
  · exact C24d_lv0_c1965
  · exact C24d_lv0_c1966
  · exact C24d_lv0_c1967
  · exact C24d_lv0_c1968
  · exact C24d_lv0_c1969
  · exact C24d_lv0_c1970
  · exact C24d_lv0_c1971
  · exact C24d_lv0_c1972
  · exact C24d_lv0_c1973
  · exact C24d_lv0_c1974
  · exact C24d_lv0_c1975
  · exact C24d_lv0_c1976
  · exact C24d_lv0_c1977
  · exact C24d_lv0_c1978
  · exact C24d_lv0_c1979
  · exact C24d_lv0_c1980
  · exact C24d_lv0_c1981
  · exact C24d_lv0_c1982
  · exact C24d_lv0_c1983
  · exact C24d_lv0_c1984
  · exact C24d_lv0_c1985
  · exact C24d_lv0_c1986
  · exact C24d_lv0_c1987
  · exact C24d_lv0_c1988
  · exact C24d_lv0_c1989
  · exact C24d_lv0_c1990
  · exact C24d_lv0_c1991
  · exact C24d_lv0_c1992
  · exact C24d_lv0_c1993

end CFSG.LeanEval.Ore.Fi24S
