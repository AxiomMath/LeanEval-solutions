module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1280
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1281
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1282
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1283
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1284
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1285
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1286
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1287
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1288
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1289
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1290
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1291
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1292
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1293
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1294
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1295
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1296
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1297
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1298
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1299
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1300
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1301
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1302
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1303
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1304
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1305
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1306
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1307
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1308
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1309
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1310
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1311
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1312
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1313
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1314
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1315
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1316
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1317
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1318
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1319

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C29a_lv0_g32 : ∀ j, 1280 ≤ j → j < 1320 → (((C29a_cfg.Ts 0 C29a_cfg.E.idC).drop (j * 166)).take 166).all (okT C29a_cfg (C29a_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C29a_lv0_c1280
  · exact C29a_lv0_c1281
  · exact C29a_lv0_c1282
  · exact C29a_lv0_c1283
  · exact C29a_lv0_c1284
  · exact C29a_lv0_c1285
  · exact C29a_lv0_c1286
  · exact C29a_lv0_c1287
  · exact C29a_lv0_c1288
  · exact C29a_lv0_c1289
  · exact C29a_lv0_c1290
  · exact C29a_lv0_c1291
  · exact C29a_lv0_c1292
  · exact C29a_lv0_c1293
  · exact C29a_lv0_c1294
  · exact C29a_lv0_c1295
  · exact C29a_lv0_c1296
  · exact C29a_lv0_c1297
  · exact C29a_lv0_c1298
  · exact C29a_lv0_c1299
  · exact C29a_lv0_c1300
  · exact C29a_lv0_c1301
  · exact C29a_lv0_c1302
  · exact C29a_lv0_c1303
  · exact C29a_lv0_c1304
  · exact C29a_lv0_c1305
  · exact C29a_lv0_c1306
  · exact C29a_lv0_c1307
  · exact C29a_lv0_c1308
  · exact C29a_lv0_c1309
  · exact C29a_lv0_c1310
  · exact C29a_lv0_c1311
  · exact C29a_lv0_c1312
  · exact C29a_lv0_c1313
  · exact C29a_lv0_c1314
  · exact C29a_lv0_c1315
  · exact C29a_lv0_c1316
  · exact C29a_lv0_c1317
  · exact C29a_lv0_c1318
  · exact C29a_lv0_c1319

end CFSG.LeanEval.Ore.Fi24S
