module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_960
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_961
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_962
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_963
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_964
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_965
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_966
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_967
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_968
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_969
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_970
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_971
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_972
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_973
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_974
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_975
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_976
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_977
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_978
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_979
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_980
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_981
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_982
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_983
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_984
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_985
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_986
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_987
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_988
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_989
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_990
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_991
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_992
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_993
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_994
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_995
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_996
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_997
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_998
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_999

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C24d_lv0_g24 : ∀ j, 960 ≤ j → j < 1000 → (((C24d_cfg.Ts 0 C24d_cfg.E.idC).drop (j * 154)).take 154).all (okT C24d_cfg (C24d_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C24d_lv0_c960
  · exact C24d_lv0_c961
  · exact C24d_lv0_c962
  · exact C24d_lv0_c963
  · exact C24d_lv0_c964
  · exact C24d_lv0_c965
  · exact C24d_lv0_c966
  · exact C24d_lv0_c967
  · exact C24d_lv0_c968
  · exact C24d_lv0_c969
  · exact C24d_lv0_c970
  · exact C24d_lv0_c971
  · exact C24d_lv0_c972
  · exact C24d_lv0_c973
  · exact C24d_lv0_c974
  · exact C24d_lv0_c975
  · exact C24d_lv0_c976
  · exact C24d_lv0_c977
  · exact C24d_lv0_c978
  · exact C24d_lv0_c979
  · exact C24d_lv0_c980
  · exact C24d_lv0_c981
  · exact C24d_lv0_c982
  · exact C24d_lv0_c983
  · exact C24d_lv0_c984
  · exact C24d_lv0_c985
  · exact C24d_lv0_c986
  · exact C24d_lv0_c987
  · exact C24d_lv0_c988
  · exact C24d_lv0_c989
  · exact C24d_lv0_c990
  · exact C24d_lv0_c991
  · exact C24d_lv0_c992
  · exact C24d_lv0_c993
  · exact C24d_lv0_c994
  · exact C24d_lv0_c995
  · exact C24d_lv0_c996
  · exact C24d_lv0_c997
  · exact C24d_lv0_c998
  · exact C24d_lv0_c999

end CFSG.LeanEval.Ore.Fi24S
