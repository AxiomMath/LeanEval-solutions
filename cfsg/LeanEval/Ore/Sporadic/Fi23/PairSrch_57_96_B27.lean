module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1728
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1729
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1730
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1731
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1732
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1733
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1734
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1735
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1736
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1737
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1738
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1739
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1740
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1741
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1742
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1743
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1744
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1745
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1746
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1747
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1748
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1749
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1750
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1751
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1752
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1753
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1754
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1755
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1756
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1757
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1758
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1759
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1760
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1761
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1762
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1763
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1764
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1765
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1766
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1767
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1768
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1769
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1770
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1771
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1772
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1773
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1774
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1775
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1776
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1777
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1778
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1779
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1780
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1781
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1782
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1783
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1784
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1785
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1786
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1787
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1788
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1789
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1790
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1791

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

theorem blk_57_96_27 : ∀ c, 1728 ≤ c → c < 1792 →
    ((((cfgP ⟨57, by decide⟩ ⟨96, by decide⟩).Ts 0 []).drop (10 * c)).take 10).all
    (fun t => (cfgP ⟨57, by decide⟩ ⟨96, by decide⟩).subT 5 0 [] t == 0) = true := by
  intro c h1 h2
  interval_cases c
  · exact sc_57_96_1728
  · exact sc_57_96_1729
  · exact sc_57_96_1730
  · exact sc_57_96_1731
  · exact sc_57_96_1732
  · exact sc_57_96_1733
  · exact sc_57_96_1734
  · exact sc_57_96_1735
  · exact sc_57_96_1736
  · exact sc_57_96_1737
  · exact sc_57_96_1738
  · exact sc_57_96_1739
  · exact sc_57_96_1740
  · exact sc_57_96_1741
  · exact sc_57_96_1742
  · exact sc_57_96_1743
  · exact sc_57_96_1744
  · exact sc_57_96_1745
  · exact sc_57_96_1746
  · exact sc_57_96_1747
  · exact sc_57_96_1748
  · exact sc_57_96_1749
  · exact sc_57_96_1750
  · exact sc_57_96_1751
  · exact sc_57_96_1752
  · exact sc_57_96_1753
  · exact sc_57_96_1754
  · exact sc_57_96_1755
  · exact sc_57_96_1756
  · exact sc_57_96_1757
  · exact sc_57_96_1758
  · exact sc_57_96_1759
  · exact sc_57_96_1760
  · exact sc_57_96_1761
  · exact sc_57_96_1762
  · exact sc_57_96_1763
  · exact sc_57_96_1764
  · exact sc_57_96_1765
  · exact sc_57_96_1766
  · exact sc_57_96_1767
  · exact sc_57_96_1768
  · exact sc_57_96_1769
  · exact sc_57_96_1770
  · exact sc_57_96_1771
  · exact sc_57_96_1772
  · exact sc_57_96_1773
  · exact sc_57_96_1774
  · exact sc_57_96_1775
  · exact sc_57_96_1776
  · exact sc_57_96_1777
  · exact sc_57_96_1778
  · exact sc_57_96_1779
  · exact sc_57_96_1780
  · exact sc_57_96_1781
  · exact sc_57_96_1782
  · exact sc_57_96_1783
  · exact sc_57_96_1784
  · exact sc_57_96_1785
  · exact sc_57_96_1786
  · exact sc_57_96_1787
  · exact sc_57_96_1788
  · exact sc_57_96_1789
  · exact sc_57_96_1790
  · exact sc_57_96_1791

end CFSG.LeanEval.Ore.Fi23S.Asm
