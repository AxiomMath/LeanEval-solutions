module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1320
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1321
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1322
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1323
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1324
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1325
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1326
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1327
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1328
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1329
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1330
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1331
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1332
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1333
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1334
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1335
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1336
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1337
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1338
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1339
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1340
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1341
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1342
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1343
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1344
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1345
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1346
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1347
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1348
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1349
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1350
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1351
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1352
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1353
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1354
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1355
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1356
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1357
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1358
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1359

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C12j_lv0_g33 : ∀ j, 1320 ≤ j → j < 1360 → (((C12j_cfg.Ts 0 C12j_cfg.E.idC).drop (j * 224)).take 224).all (okT C12j_cfg (C12j_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C12j_lv0_c1320
  · exact C12j_lv0_c1321
  · exact C12j_lv0_c1322
  · exact C12j_lv0_c1323
  · exact C12j_lv0_c1324
  · exact C12j_lv0_c1325
  · exact C12j_lv0_c1326
  · exact C12j_lv0_c1327
  · exact C12j_lv0_c1328
  · exact C12j_lv0_c1329
  · exact C12j_lv0_c1330
  · exact C12j_lv0_c1331
  · exact C12j_lv0_c1332
  · exact C12j_lv0_c1333
  · exact C12j_lv0_c1334
  · exact C12j_lv0_c1335
  · exact C12j_lv0_c1336
  · exact C12j_lv0_c1337
  · exact C12j_lv0_c1338
  · exact C12j_lv0_c1339
  · exact C12j_lv0_c1340
  · exact C12j_lv0_c1341
  · exact C12j_lv0_c1342
  · exact C12j_lv0_c1343
  · exact C12j_lv0_c1344
  · exact C12j_lv0_c1345
  · exact C12j_lv0_c1346
  · exact C12j_lv0_c1347
  · exact C12j_lv0_c1348
  · exact C12j_lv0_c1349
  · exact C12j_lv0_c1350
  · exact C12j_lv0_c1351
  · exact C12j_lv0_c1352
  · exact C12j_lv0_c1353
  · exact C12j_lv0_c1354
  · exact C12j_lv0_c1355
  · exact C12j_lv0_c1356
  · exact C12j_lv0_c1357
  · exact C12j_lv0_c1358
  · exact C12j_lv0_c1359

end CFSG.LeanEval.Ore.Fi24S
