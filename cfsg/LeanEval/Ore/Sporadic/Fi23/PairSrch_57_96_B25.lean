module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1600
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1601
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1602
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1603
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1604
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1605
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1606
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1607
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1608
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1609
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1610
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1611
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1612
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1613
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1614
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1615
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1616
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1617
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1618
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1619
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1620
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1621
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1622
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1623
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1624
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1625
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1626
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1627
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1628
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1629
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1630
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1631
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1632
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1633
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1634
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1635
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1636
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1637
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1638
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1639
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1640
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1641
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1642
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1643
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1644
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1645
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1646
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1647
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1648
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1649
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1650
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1651
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1652
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1653
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1654
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1655
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1656
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1657
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1658
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1659
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1660
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1661
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1662
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1663

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

theorem blk_57_96_25 : ∀ c, 1600 ≤ c → c < 1664 →
    ((((cfgP ⟨57, by decide⟩ ⟨96, by decide⟩).Ts 0 []).drop (10 * c)).take 10).all
    (fun t => (cfgP ⟨57, by decide⟩ ⟨96, by decide⟩).subT 5 0 [] t == 0) = true := by
  intro c h1 h2
  interval_cases c
  · exact sc_57_96_1600
  · exact sc_57_96_1601
  · exact sc_57_96_1602
  · exact sc_57_96_1603
  · exact sc_57_96_1604
  · exact sc_57_96_1605
  · exact sc_57_96_1606
  · exact sc_57_96_1607
  · exact sc_57_96_1608
  · exact sc_57_96_1609
  · exact sc_57_96_1610
  · exact sc_57_96_1611
  · exact sc_57_96_1612
  · exact sc_57_96_1613
  · exact sc_57_96_1614
  · exact sc_57_96_1615
  · exact sc_57_96_1616
  · exact sc_57_96_1617
  · exact sc_57_96_1618
  · exact sc_57_96_1619
  · exact sc_57_96_1620
  · exact sc_57_96_1621
  · exact sc_57_96_1622
  · exact sc_57_96_1623
  · exact sc_57_96_1624
  · exact sc_57_96_1625
  · exact sc_57_96_1626
  · exact sc_57_96_1627
  · exact sc_57_96_1628
  · exact sc_57_96_1629
  · exact sc_57_96_1630
  · exact sc_57_96_1631
  · exact sc_57_96_1632
  · exact sc_57_96_1633
  · exact sc_57_96_1634
  · exact sc_57_96_1635
  · exact sc_57_96_1636
  · exact sc_57_96_1637
  · exact sc_57_96_1638
  · exact sc_57_96_1639
  · exact sc_57_96_1640
  · exact sc_57_96_1641
  · exact sc_57_96_1642
  · exact sc_57_96_1643
  · exact sc_57_96_1644
  · exact sc_57_96_1645
  · exact sc_57_96_1646
  · exact sc_57_96_1647
  · exact sc_57_96_1648
  · exact sc_57_96_1649
  · exact sc_57_96_1650
  · exact sc_57_96_1651
  · exact sc_57_96_1652
  · exact sc_57_96_1653
  · exact sc_57_96_1654
  · exact sc_57_96_1655
  · exact sc_57_96_1656
  · exact sc_57_96_1657
  · exact sc_57_96_1658
  · exact sc_57_96_1659
  · exact sc_57_96_1660
  · exact sc_57_96_1661
  · exact sc_57_96_1662
  · exact sc_57_96_1663

end CFSG.LeanEval.Ore.Fi23S.Asm
