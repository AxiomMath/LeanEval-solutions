module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1080
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1081
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1082
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1083
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1084
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1085
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1086
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1087
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1088
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1089
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1090
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1091
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1092
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1093
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1094
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1095
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1096
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1097
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1098
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1099
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1100
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1101
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1102
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1103
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1104
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1105
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1106
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1107
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1108
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1109
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1110
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1111
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1112
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1113
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1114
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1115
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1116
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1117
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1118
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1119

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C12j_lv0_g27 : ∀ j, 1080 ≤ j → j < 1120 → (((C12j_cfg.Ts 0 C12j_cfg.E.idC).drop (j * 224)).take 224).all (okT C12j_cfg (C12j_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C12j_lv0_c1080
  · exact C12j_lv0_c1081
  · exact C12j_lv0_c1082
  · exact C12j_lv0_c1083
  · exact C12j_lv0_c1084
  · exact C12j_lv0_c1085
  · exact C12j_lv0_c1086
  · exact C12j_lv0_c1087
  · exact C12j_lv0_c1088
  · exact C12j_lv0_c1089
  · exact C12j_lv0_c1090
  · exact C12j_lv0_c1091
  · exact C12j_lv0_c1092
  · exact C12j_lv0_c1093
  · exact C12j_lv0_c1094
  · exact C12j_lv0_c1095
  · exact C12j_lv0_c1096
  · exact C12j_lv0_c1097
  · exact C12j_lv0_c1098
  · exact C12j_lv0_c1099
  · exact C12j_lv0_c1100
  · exact C12j_lv0_c1101
  · exact C12j_lv0_c1102
  · exact C12j_lv0_c1103
  · exact C12j_lv0_c1104
  · exact C12j_lv0_c1105
  · exact C12j_lv0_c1106
  · exact C12j_lv0_c1107
  · exact C12j_lv0_c1108
  · exact C12j_lv0_c1109
  · exact C12j_lv0_c1110
  · exact C12j_lv0_c1111
  · exact C12j_lv0_c1112
  · exact C12j_lv0_c1113
  · exact C12j_lv0_c1114
  · exact C12j_lv0_c1115
  · exact C12j_lv0_c1116
  · exact C12j_lv0_c1117
  · exact C12j_lv0_c1118
  · exact C12j_lv0_c1119

end CFSG.LeanEval.Ore.Fi24S
