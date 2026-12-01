module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1200
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1201
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1202
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1203
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1204
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1205
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1206
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1207
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1208
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1209
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1210
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1211
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1212
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1213
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1214
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1215
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1216
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1217
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1218
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1219
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1220
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1221
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1222
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1223
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1224
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1225
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1226
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1227
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1228
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1229
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1230
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1231
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1232
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1233
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1234
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1235
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1236
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1237
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1238
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1239

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C24d_lv0_g30 : ∀ j, 1200 ≤ j → j < 1240 → (((C24d_cfg.Ts 0 C24d_cfg.E.idC).drop (j * 154)).take 154).all (okT C24d_cfg (C24d_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C24d_lv0_c1200
  · exact C24d_lv0_c1201
  · exact C24d_lv0_c1202
  · exact C24d_lv0_c1203
  · exact C24d_lv0_c1204
  · exact C24d_lv0_c1205
  · exact C24d_lv0_c1206
  · exact C24d_lv0_c1207
  · exact C24d_lv0_c1208
  · exact C24d_lv0_c1209
  · exact C24d_lv0_c1210
  · exact C24d_lv0_c1211
  · exact C24d_lv0_c1212
  · exact C24d_lv0_c1213
  · exact C24d_lv0_c1214
  · exact C24d_lv0_c1215
  · exact C24d_lv0_c1216
  · exact C24d_lv0_c1217
  · exact C24d_lv0_c1218
  · exact C24d_lv0_c1219
  · exact C24d_lv0_c1220
  · exact C24d_lv0_c1221
  · exact C24d_lv0_c1222
  · exact C24d_lv0_c1223
  · exact C24d_lv0_c1224
  · exact C24d_lv0_c1225
  · exact C24d_lv0_c1226
  · exact C24d_lv0_c1227
  · exact C24d_lv0_c1228
  · exact C24d_lv0_c1229
  · exact C24d_lv0_c1230
  · exact C24d_lv0_c1231
  · exact C24d_lv0_c1232
  · exact C24d_lv0_c1233
  · exact C24d_lv0_c1234
  · exact C24d_lv0_c1235
  · exact C24d_lv0_c1236
  · exact C24d_lv0_c1237
  · exact C24d_lv0_c1238
  · exact C24d_lv0_c1239

end CFSG.LeanEval.Ore.Fi24S
