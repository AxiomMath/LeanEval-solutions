module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1536
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1537
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1538
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1539
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1540
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1541
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1542
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1543
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1544
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1545
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1546
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1547
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1548
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1549
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1550
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1551
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1552
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1553
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1554
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1555
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1556
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1557
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1558
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1559
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1560
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1561
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1562
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1563
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1564
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1565
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1566
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1567
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1568
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1569
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1570
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1571
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1572
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1573
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1574
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1575
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1576
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1577
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1578
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1579
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1580
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1581
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1582
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1583
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1584
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1585
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1586
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1587
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1588
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1589
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1590
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1591
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1592
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1593
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1594
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1595
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1596
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1597
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1598
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1599

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

theorem blk_57_96_24 : ∀ c, 1536 ≤ c → c < 1600 →
    ((((cfgP ⟨57, by decide⟩ ⟨96, by decide⟩).Ts 0 []).drop (10 * c)).take 10).all
    (fun t => (cfgP ⟨57, by decide⟩ ⟨96, by decide⟩).subT 5 0 [] t == 0) = true := by
  intro c h1 h2
  interval_cases c
  · exact sc_57_96_1536
  · exact sc_57_96_1537
  · exact sc_57_96_1538
  · exact sc_57_96_1539
  · exact sc_57_96_1540
  · exact sc_57_96_1541
  · exact sc_57_96_1542
  · exact sc_57_96_1543
  · exact sc_57_96_1544
  · exact sc_57_96_1545
  · exact sc_57_96_1546
  · exact sc_57_96_1547
  · exact sc_57_96_1548
  · exact sc_57_96_1549
  · exact sc_57_96_1550
  · exact sc_57_96_1551
  · exact sc_57_96_1552
  · exact sc_57_96_1553
  · exact sc_57_96_1554
  · exact sc_57_96_1555
  · exact sc_57_96_1556
  · exact sc_57_96_1557
  · exact sc_57_96_1558
  · exact sc_57_96_1559
  · exact sc_57_96_1560
  · exact sc_57_96_1561
  · exact sc_57_96_1562
  · exact sc_57_96_1563
  · exact sc_57_96_1564
  · exact sc_57_96_1565
  · exact sc_57_96_1566
  · exact sc_57_96_1567
  · exact sc_57_96_1568
  · exact sc_57_96_1569
  · exact sc_57_96_1570
  · exact sc_57_96_1571
  · exact sc_57_96_1572
  · exact sc_57_96_1573
  · exact sc_57_96_1574
  · exact sc_57_96_1575
  · exact sc_57_96_1576
  · exact sc_57_96_1577
  · exact sc_57_96_1578
  · exact sc_57_96_1579
  · exact sc_57_96_1580
  · exact sc_57_96_1581
  · exact sc_57_96_1582
  · exact sc_57_96_1583
  · exact sc_57_96_1584
  · exact sc_57_96_1585
  · exact sc_57_96_1586
  · exact sc_57_96_1587
  · exact sc_57_96_1588
  · exact sc_57_96_1589
  · exact sc_57_96_1590
  · exact sc_57_96_1591
  · exact sc_57_96_1592
  · exact sc_57_96_1593
  · exact sc_57_96_1594
  · exact sc_57_96_1595
  · exact sc_57_96_1596
  · exact sc_57_96_1597
  · exact sc_57_96_1598
  · exact sc_57_96_1599

end CFSG.LeanEval.Ore.Fi23S.Asm
