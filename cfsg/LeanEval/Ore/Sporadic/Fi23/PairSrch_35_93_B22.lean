module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1408
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1409
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1410
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1411
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1412
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1413
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1414
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1415
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1416
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1417
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1418
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1419
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1420
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1421
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1422
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1423
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1424
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1425
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1426
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1427
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1428
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1429
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1430
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1431
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1432
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1433
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1434
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1435
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1436
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1437
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1438
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1439
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1440
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1441
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1442
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1443
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1444
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1445
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1446
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1447
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1448
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1449
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1450
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1451
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1452
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1453
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1454
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1455
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1456
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1457
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1458
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1459
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1460
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1461
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1462
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1463
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1464
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1465
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1466
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1467
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1468
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1469
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1470
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1471

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

theorem blk_35_93_22 : ∀ c, 1408 ≤ c → c < 1472 →
    ((((cfgP ⟨35, by decide⟩ ⟨93, by decide⟩).Ts 0 []).drop (10 * c)).take 10).all
    (fun t => (cfgP ⟨35, by decide⟩ ⟨93, by decide⟩).subT 5 0 [] t == 0) = true := by
  intro c h1 h2
  interval_cases c
  · exact sc_35_93_1408
  · exact sc_35_93_1409
  · exact sc_35_93_1410
  · exact sc_35_93_1411
  · exact sc_35_93_1412
  · exact sc_35_93_1413
  · exact sc_35_93_1414
  · exact sc_35_93_1415
  · exact sc_35_93_1416
  · exact sc_35_93_1417
  · exact sc_35_93_1418
  · exact sc_35_93_1419
  · exact sc_35_93_1420
  · exact sc_35_93_1421
  · exact sc_35_93_1422
  · exact sc_35_93_1423
  · exact sc_35_93_1424
  · exact sc_35_93_1425
  · exact sc_35_93_1426
  · exact sc_35_93_1427
  · exact sc_35_93_1428
  · exact sc_35_93_1429
  · exact sc_35_93_1430
  · exact sc_35_93_1431
  · exact sc_35_93_1432
  · exact sc_35_93_1433
  · exact sc_35_93_1434
  · exact sc_35_93_1435
  · exact sc_35_93_1436
  · exact sc_35_93_1437
  · exact sc_35_93_1438
  · exact sc_35_93_1439
  · exact sc_35_93_1440
  · exact sc_35_93_1441
  · exact sc_35_93_1442
  · exact sc_35_93_1443
  · exact sc_35_93_1444
  · exact sc_35_93_1445
  · exact sc_35_93_1446
  · exact sc_35_93_1447
  · exact sc_35_93_1448
  · exact sc_35_93_1449
  · exact sc_35_93_1450
  · exact sc_35_93_1451
  · exact sc_35_93_1452
  · exact sc_35_93_1453
  · exact sc_35_93_1454
  · exact sc_35_93_1455
  · exact sc_35_93_1456
  · exact sc_35_93_1457
  · exact sc_35_93_1458
  · exact sc_35_93_1459
  · exact sc_35_93_1460
  · exact sc_35_93_1461
  · exact sc_35_93_1462
  · exact sc_35_93_1463
  · exact sc_35_93_1464
  · exact sc_35_93_1465
  · exact sc_35_93_1466
  · exact sc_35_93_1467
  · exact sc_35_93_1468
  · exact sc_35_93_1469
  · exact sc_35_93_1470
  · exact sc_35_93_1471

end CFSG.LeanEval.Ore.Fi23S.Asm
