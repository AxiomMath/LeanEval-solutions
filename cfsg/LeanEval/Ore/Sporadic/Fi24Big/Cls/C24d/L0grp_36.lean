module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1440
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1441
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1442
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1443
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1444
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1445
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1446
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1447
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1448
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1449
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1450
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1451
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1452
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1453
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1454
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1455
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1456
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1457
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1458
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1459
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1460
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1461
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1462
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1463
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1464
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1465
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1466
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1467
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1468
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1469
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1470
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1471
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1472
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1473
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1474
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1475
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1476
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1477
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1478
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_1479

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C24d_lv0_g36 : ∀ j, 1440 ≤ j → j < 1480 → (((C24d_cfg.Ts 0 C24d_cfg.E.idC).drop (j * 154)).take 154).all (okT C24d_cfg (C24d_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C24d_lv0_c1440
  · exact C24d_lv0_c1441
  · exact C24d_lv0_c1442
  · exact C24d_lv0_c1443
  · exact C24d_lv0_c1444
  · exact C24d_lv0_c1445
  · exact C24d_lv0_c1446
  · exact C24d_lv0_c1447
  · exact C24d_lv0_c1448
  · exact C24d_lv0_c1449
  · exact C24d_lv0_c1450
  · exact C24d_lv0_c1451
  · exact C24d_lv0_c1452
  · exact C24d_lv0_c1453
  · exact C24d_lv0_c1454
  · exact C24d_lv0_c1455
  · exact C24d_lv0_c1456
  · exact C24d_lv0_c1457
  · exact C24d_lv0_c1458
  · exact C24d_lv0_c1459
  · exact C24d_lv0_c1460
  · exact C24d_lv0_c1461
  · exact C24d_lv0_c1462
  · exact C24d_lv0_c1463
  · exact C24d_lv0_c1464
  · exact C24d_lv0_c1465
  · exact C24d_lv0_c1466
  · exact C24d_lv0_c1467
  · exact C24d_lv0_c1468
  · exact C24d_lv0_c1469
  · exact C24d_lv0_c1470
  · exact C24d_lv0_c1471
  · exact C24d_lv0_c1472
  · exact C24d_lv0_c1473
  · exact C24d_lv0_c1474
  · exact C24d_lv0_c1475
  · exact C24d_lv0_c1476
  · exact C24d_lv0_c1477
  · exact C24d_lv0_c1478
  · exact C24d_lv0_c1479

end CFSG.LeanEval.Ore.Fi24S
