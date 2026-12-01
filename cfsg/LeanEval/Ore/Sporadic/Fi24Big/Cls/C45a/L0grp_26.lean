module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45a.L0_1040
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45a.L0_1041
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45a.L0_1042
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45a.L0_1043
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45a.L0_1044
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45a.L0_1045
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45a.L0_1046
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45a.L0_1047
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45a.L0_1048
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45a.L0_1049
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45a.L0_1050
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45a.L0_1051
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45a.L0_1052
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45a.L0_1053
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45a.L0_1054
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45a.L0_1055
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45a.L0_1056
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45a.L0_1057
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45a.L0_1058
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45a.L0_1059
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45a.L0_1060
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45a.L0_1061
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45a.L0_1062
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45a.L0_1063
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45a.L0_1064
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45a.L0_1065
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45a.L0_1066
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45a.L0_1067
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45a.L0_1068
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45a.L0_1069
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45a.L0_1070
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45a.L0_1071
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45a.L0_1072
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45a.L0_1073
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45a.L0_1074
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45a.L0_1075
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45a.L0_1076
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45a.L0_1077
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45a.L0_1078
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45a.L0_1079

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C45a_lv0_g26 : ∀ j, 1040 ≤ j → j < 1080 → (((C45a_cfg.Ts 0 C45a_cfg.E.idC).drop (j * 277)).take 277).all (okT C45a_cfg (C45a_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C45a_lv0_c1040
  · exact C45a_lv0_c1041
  · exact C45a_lv0_c1042
  · exact C45a_lv0_c1043
  · exact C45a_lv0_c1044
  · exact C45a_lv0_c1045
  · exact C45a_lv0_c1046
  · exact C45a_lv0_c1047
  · exact C45a_lv0_c1048
  · exact C45a_lv0_c1049
  · exact C45a_lv0_c1050
  · exact C45a_lv0_c1051
  · exact C45a_lv0_c1052
  · exact C45a_lv0_c1053
  · exact C45a_lv0_c1054
  · exact C45a_lv0_c1055
  · exact C45a_lv0_c1056
  · exact C45a_lv0_c1057
  · exact C45a_lv0_c1058
  · exact C45a_lv0_c1059
  · exact C45a_lv0_c1060
  · exact C45a_lv0_c1061
  · exact C45a_lv0_c1062
  · exact C45a_lv0_c1063
  · exact C45a_lv0_c1064
  · exact C45a_lv0_c1065
  · exact C45a_lv0_c1066
  · exact C45a_lv0_c1067
  · exact C45a_lv0_c1068
  · exact C45a_lv0_c1069
  · exact C45a_lv0_c1070
  · exact C45a_lv0_c1071
  · exact C45a_lv0_c1072
  · exact C45a_lv0_c1073
  · exact C45a_lv0_c1074
  · exact C45a_lv0_c1075
  · exact C45a_lv0_c1076
  · exact C45a_lv0_c1077
  · exact C45a_lv0_c1078
  · exact C45a_lv0_c1079

end CFSG.LeanEval.Ore.Fi24S
