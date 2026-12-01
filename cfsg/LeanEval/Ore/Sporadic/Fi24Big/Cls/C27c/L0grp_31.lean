module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_1240
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_1241
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_1242
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_1243
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_1244
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_1245
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_1246
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_1247
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_1248
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_1249
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_1250
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_1251
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_1252
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_1253
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_1254
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_1255
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_1256
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_1257
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_1258
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_1259
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_1260
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_1261
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_1262
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_1263
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_1264
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_1265
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_1266
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_1267
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_1268
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_1269
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_1270
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_1271
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_1272
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_1273
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_1274
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_1275
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_1276
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_1277
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_1278
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_1279

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C27c_lv0_g31 : ∀ j, 1240 ≤ j → j < 1280 → (((C27c_cfg.Ts 0 C27c_cfg.E.idC).drop (j * 187)).take 187).all (okT C27c_cfg (C27c_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C27c_lv0_c1240
  · exact C27c_lv0_c1241
  · exact C27c_lv0_c1242
  · exact C27c_lv0_c1243
  · exact C27c_lv0_c1244
  · exact C27c_lv0_c1245
  · exact C27c_lv0_c1246
  · exact C27c_lv0_c1247
  · exact C27c_lv0_c1248
  · exact C27c_lv0_c1249
  · exact C27c_lv0_c1250
  · exact C27c_lv0_c1251
  · exact C27c_lv0_c1252
  · exact C27c_lv0_c1253
  · exact C27c_lv0_c1254
  · exact C27c_lv0_c1255
  · exact C27c_lv0_c1256
  · exact C27c_lv0_c1257
  · exact C27c_lv0_c1258
  · exact C27c_lv0_c1259
  · exact C27c_lv0_c1260
  · exact C27c_lv0_c1261
  · exact C27c_lv0_c1262
  · exact C27c_lv0_c1263
  · exact C27c_lv0_c1264
  · exact C27c_lv0_c1265
  · exact C27c_lv0_c1266
  · exact C27c_lv0_c1267
  · exact C27c_lv0_c1268
  · exact C27c_lv0_c1269
  · exact C27c_lv0_c1270
  · exact C27c_lv0_c1271
  · exact C27c_lv0_c1272
  · exact C27c_lv0_c1273
  · exact C27c_lv0_c1274
  · exact C27c_lv0_c1275
  · exact C27c_lv0_c1276
  · exact C27c_lv0_c1277
  · exact C27c_lv0_c1278
  · exact C27c_lv0_c1279

end CFSG.LeanEval.Ore.Fi24S
