module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1160
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1161
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1162
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1163
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1164
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1165
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1166
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1167
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1168
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1169
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1170
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1171
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1172
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1173
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1174
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1175
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1176
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1177
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1178
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1179
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1180
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1181
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1182
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1183
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1184
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1185
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1186
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1187
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1188
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1189
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1190
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1191
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1192
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1193
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1194
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1195
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1196
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1197
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1198
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1199

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C24d_lv0_g29 : ∀ j, 1160 ≤ j → j < 1200 → (((C24d_cfg.Ts 0 C24d_cfg.E.idC).drop (j * 154)).take 154).all (okT C24d_cfg (C24d_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C24d_lv0_c1160
  · exact C24d_lv0_c1161
  · exact C24d_lv0_c1162
  · exact C24d_lv0_c1163
  · exact C24d_lv0_c1164
  · exact C24d_lv0_c1165
  · exact C24d_lv0_c1166
  · exact C24d_lv0_c1167
  · exact C24d_lv0_c1168
  · exact C24d_lv0_c1169
  · exact C24d_lv0_c1170
  · exact C24d_lv0_c1171
  · exact C24d_lv0_c1172
  · exact C24d_lv0_c1173
  · exact C24d_lv0_c1174
  · exact C24d_lv0_c1175
  · exact C24d_lv0_c1176
  · exact C24d_lv0_c1177
  · exact C24d_lv0_c1178
  · exact C24d_lv0_c1179
  · exact C24d_lv0_c1180
  · exact C24d_lv0_c1181
  · exact C24d_lv0_c1182
  · exact C24d_lv0_c1183
  · exact C24d_lv0_c1184
  · exact C24d_lv0_c1185
  · exact C24d_lv0_c1186
  · exact C24d_lv0_c1187
  · exact C24d_lv0_c1188
  · exact C24d_lv0_c1189
  · exact C24d_lv0_c1190
  · exact C24d_lv0_c1191
  · exact C24d_lv0_c1192
  · exact C24d_lv0_c1193
  · exact C24d_lv0_c1194
  · exact C24d_lv0_c1195
  · exact C24d_lv0_c1196
  · exact C24d_lv0_c1197
  · exact C24d_lv0_c1198
  · exact C24d_lv0_c1199

end CFSG.LeanEval.Ore.Fi24S
