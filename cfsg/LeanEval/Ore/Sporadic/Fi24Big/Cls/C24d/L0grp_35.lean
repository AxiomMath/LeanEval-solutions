module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1400
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1401
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1402
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1403
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1404
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1405
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1406
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1407
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1408
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1409
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1410
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1411
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1412
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1413
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1414
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1415
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1416
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1417
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1418
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1419
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1420
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1421
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1422
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1423
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1424
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1425
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1426
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1427
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1428
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1429
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1430
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1431
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1432
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1433
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1434
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1435
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1436
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1437
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1438
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1439

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C24d_lv0_g35 : ∀ j, 1400 ≤ j → j < 1440 → (((C24d_cfg.Ts 0 C24d_cfg.E.idC).drop (j * 154)).take 154).all (okT C24d_cfg (C24d_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C24d_lv0_c1400
  · exact C24d_lv0_c1401
  · exact C24d_lv0_c1402
  · exact C24d_lv0_c1403
  · exact C24d_lv0_c1404
  · exact C24d_lv0_c1405
  · exact C24d_lv0_c1406
  · exact C24d_lv0_c1407
  · exact C24d_lv0_c1408
  · exact C24d_lv0_c1409
  · exact C24d_lv0_c1410
  · exact C24d_lv0_c1411
  · exact C24d_lv0_c1412
  · exact C24d_lv0_c1413
  · exact C24d_lv0_c1414
  · exact C24d_lv0_c1415
  · exact C24d_lv0_c1416
  · exact C24d_lv0_c1417
  · exact C24d_lv0_c1418
  · exact C24d_lv0_c1419
  · exact C24d_lv0_c1420
  · exact C24d_lv0_c1421
  · exact C24d_lv0_c1422
  · exact C24d_lv0_c1423
  · exact C24d_lv0_c1424
  · exact C24d_lv0_c1425
  · exact C24d_lv0_c1426
  · exact C24d_lv0_c1427
  · exact C24d_lv0_c1428
  · exact C24d_lv0_c1429
  · exact C24d_lv0_c1430
  · exact C24d_lv0_c1431
  · exact C24d_lv0_c1432
  · exact C24d_lv0_c1433
  · exact C24d_lv0_c1434
  · exact C24d_lv0_c1435
  · exact C24d_lv0_c1436
  · exact C24d_lv0_c1437
  · exact C24d_lv0_c1438
  · exact C24d_lv0_c1439

end CFSG.LeanEval.Ore.Fi24S
