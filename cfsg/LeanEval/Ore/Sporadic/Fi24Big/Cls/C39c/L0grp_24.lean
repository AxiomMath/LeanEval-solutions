module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_960
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_961
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_962
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_963
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_964
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_965
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_966
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_967
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_968
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_969
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_970
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_971
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_972
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_973
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_974
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_975
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_976
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_977
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_978
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_979
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_980
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_981
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_982
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_983
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_984
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_985
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_986

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C39c_lv0_g24 : ∀ j, 960 ≤ j → j < 987 → (((C39c_cfg.Ts 0 C39c_cfg.E.idC).drop (j * 311)).take 311).all (okT C39c_cfg (C39c_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C39c_lv0_c960
  · exact C39c_lv0_c961
  · exact C39c_lv0_c962
  · exact C39c_lv0_c963
  · exact C39c_lv0_c964
  · exact C39c_lv0_c965
  · exact C39c_lv0_c966
  · exact C39c_lv0_c967
  · exact C39c_lv0_c968
  · exact C39c_lv0_c969
  · exact C39c_lv0_c970
  · exact C39c_lv0_c971
  · exact C39c_lv0_c972
  · exact C39c_lv0_c973
  · exact C39c_lv0_c974
  · exact C39c_lv0_c975
  · exact C39c_lv0_c976
  · exact C39c_lv0_c977
  · exact C39c_lv0_c978
  · exact C39c_lv0_c979
  · exact C39c_lv0_c980
  · exact C39c_lv0_c981
  · exact C39c_lv0_c982
  · exact C39c_lv0_c983
  · exact C39c_lv0_c984
  · exact C39c_lv0_c985
  · exact C39c_lv0_c986

end CFSG.LeanEval.Ore.Fi24S
