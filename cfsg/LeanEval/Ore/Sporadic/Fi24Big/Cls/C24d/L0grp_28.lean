module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1120
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1121
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1122
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1123
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1124
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1125
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1126
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1127
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1128
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1129
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1130
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1131
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1132
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1133
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1134
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1135
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1136
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1137
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1138
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1139
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1140
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1141
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1142
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1143
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1144
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1145
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1146
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1147
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1148
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1149
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1150
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1151
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1152
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1153
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1154
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1155
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1156
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1157
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1158
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1159

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C24d_lv0_g28 : ∀ j, 1120 ≤ j → j < 1160 → (((C24d_cfg.Ts 0 C24d_cfg.E.idC).drop (j * 154)).take 154).all (okT C24d_cfg (C24d_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C24d_lv0_c1120
  · exact C24d_lv0_c1121
  · exact C24d_lv0_c1122
  · exact C24d_lv0_c1123
  · exact C24d_lv0_c1124
  · exact C24d_lv0_c1125
  · exact C24d_lv0_c1126
  · exact C24d_lv0_c1127
  · exact C24d_lv0_c1128
  · exact C24d_lv0_c1129
  · exact C24d_lv0_c1130
  · exact C24d_lv0_c1131
  · exact C24d_lv0_c1132
  · exact C24d_lv0_c1133
  · exact C24d_lv0_c1134
  · exact C24d_lv0_c1135
  · exact C24d_lv0_c1136
  · exact C24d_lv0_c1137
  · exact C24d_lv0_c1138
  · exact C24d_lv0_c1139
  · exact C24d_lv0_c1140
  · exact C24d_lv0_c1141
  · exact C24d_lv0_c1142
  · exact C24d_lv0_c1143
  · exact C24d_lv0_c1144
  · exact C24d_lv0_c1145
  · exact C24d_lv0_c1146
  · exact C24d_lv0_c1147
  · exact C24d_lv0_c1148
  · exact C24d_lv0_c1149
  · exact C24d_lv0_c1150
  · exact C24d_lv0_c1151
  · exact C24d_lv0_c1152
  · exact C24d_lv0_c1153
  · exact C24d_lv0_c1154
  · exact C24d_lv0_c1155
  · exact C24d_lv0_c1156
  · exact C24d_lv0_c1157
  · exact C24d_lv0_c1158
  · exact C24d_lv0_c1159

end CFSG.LeanEval.Ore.Fi24S
