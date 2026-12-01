module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1472
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1473
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1474
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1475
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1476
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1477
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1478
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1479
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1480
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1481
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1482
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1483
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1484
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1485
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1486
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1487
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1488
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1489
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1490
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1491
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1492
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1493
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1494
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1495
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1496
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1497
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1498
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1499
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1500
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1501
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1502
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1503
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1504
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1505
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1506
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1507
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1508
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1509
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1510
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1511
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1512
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1513
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1514
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1515
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1516
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1517
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1518
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1519
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1520
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1521
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1522
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1523
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1524
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1525
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1526
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1527
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1528
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1529
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1530
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1531
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1532
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1533
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1534
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1535

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

theorem blk_35_93_23 : ∀ c, 1472 ≤ c → c < 1536 →
    ((((cfgP ⟨35, by decide⟩ ⟨93, by decide⟩).Ts 0 []).drop (10 * c)).take 10).all
    (fun t => (cfgP ⟨35, by decide⟩ ⟨93, by decide⟩).subT 5 0 [] t == 0) = true := by
  intro c h1 h2
  interval_cases c
  · exact sc_35_93_1472
  · exact sc_35_93_1473
  · exact sc_35_93_1474
  · exact sc_35_93_1475
  · exact sc_35_93_1476
  · exact sc_35_93_1477
  · exact sc_35_93_1478
  · exact sc_35_93_1479
  · exact sc_35_93_1480
  · exact sc_35_93_1481
  · exact sc_35_93_1482
  · exact sc_35_93_1483
  · exact sc_35_93_1484
  · exact sc_35_93_1485
  · exact sc_35_93_1486
  · exact sc_35_93_1487
  · exact sc_35_93_1488
  · exact sc_35_93_1489
  · exact sc_35_93_1490
  · exact sc_35_93_1491
  · exact sc_35_93_1492
  · exact sc_35_93_1493
  · exact sc_35_93_1494
  · exact sc_35_93_1495
  · exact sc_35_93_1496
  · exact sc_35_93_1497
  · exact sc_35_93_1498
  · exact sc_35_93_1499
  · exact sc_35_93_1500
  · exact sc_35_93_1501
  · exact sc_35_93_1502
  · exact sc_35_93_1503
  · exact sc_35_93_1504
  · exact sc_35_93_1505
  · exact sc_35_93_1506
  · exact sc_35_93_1507
  · exact sc_35_93_1508
  · exact sc_35_93_1509
  · exact sc_35_93_1510
  · exact sc_35_93_1511
  · exact sc_35_93_1512
  · exact sc_35_93_1513
  · exact sc_35_93_1514
  · exact sc_35_93_1515
  · exact sc_35_93_1516
  · exact sc_35_93_1517
  · exact sc_35_93_1518
  · exact sc_35_93_1519
  · exact sc_35_93_1520
  · exact sc_35_93_1521
  · exact sc_35_93_1522
  · exact sc_35_93_1523
  · exact sc_35_93_1524
  · exact sc_35_93_1525
  · exact sc_35_93_1526
  · exact sc_35_93_1527
  · exact sc_35_93_1528
  · exact sc_35_93_1529
  · exact sc_35_93_1530
  · exact sc_35_93_1531
  · exact sc_35_93_1532
  · exact sc_35_93_1533
  · exact sc_35_93_1534
  · exact sc_35_93_1535

end CFSG.LeanEval.Ore.Fi23S.Asm
