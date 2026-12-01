module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1360
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1361
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1362
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1363
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1364
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1365
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1366
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1367
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1368
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1369
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1370
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1371
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1372
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1373
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1374
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1375
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1376
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1377
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1378
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1379
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1380
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1381
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1382
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1383
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1384
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1385
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1386
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1387
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1388
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1389
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1390
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1391
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1392
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1393
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1394
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1395
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1396
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1397
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1398
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1399

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C24d_lv0_g34 : ∀ j, 1360 ≤ j → j < 1400 → (((C24d_cfg.Ts 0 C24d_cfg.E.idC).drop (j * 154)).take 154).all (okT C24d_cfg (C24d_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C24d_lv0_c1360
  · exact C24d_lv0_c1361
  · exact C24d_lv0_c1362
  · exact C24d_lv0_c1363
  · exact C24d_lv0_c1364
  · exact C24d_lv0_c1365
  · exact C24d_lv0_c1366
  · exact C24d_lv0_c1367
  · exact C24d_lv0_c1368
  · exact C24d_lv0_c1369
  · exact C24d_lv0_c1370
  · exact C24d_lv0_c1371
  · exact C24d_lv0_c1372
  · exact C24d_lv0_c1373
  · exact C24d_lv0_c1374
  · exact C24d_lv0_c1375
  · exact C24d_lv0_c1376
  · exact C24d_lv0_c1377
  · exact C24d_lv0_c1378
  · exact C24d_lv0_c1379
  · exact C24d_lv0_c1380
  · exact C24d_lv0_c1381
  · exact C24d_lv0_c1382
  · exact C24d_lv0_c1383
  · exact C24d_lv0_c1384
  · exact C24d_lv0_c1385
  · exact C24d_lv0_c1386
  · exact C24d_lv0_c1387
  · exact C24d_lv0_c1388
  · exact C24d_lv0_c1389
  · exact C24d_lv0_c1390
  · exact C24d_lv0_c1391
  · exact C24d_lv0_c1392
  · exact C24d_lv0_c1393
  · exact C24d_lv0_c1394
  · exact C24d_lv0_c1395
  · exact C24d_lv0_c1396
  · exact C24d_lv0_c1397
  · exact C24d_lv0_c1398
  · exact C24d_lv0_c1399

end CFSG.LeanEval.Ore.Fi24S
