module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1792
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1793
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1794
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1795
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1796
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1797
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1798
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1799
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1800
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1801
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1802
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1803
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1804
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1805
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1806
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1807
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1808
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1809
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1810
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1811
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1812
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1813
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1814
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1815
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1816
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1817
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1818
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1819
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1820
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1821
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1822
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1823
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1824
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1825
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1826
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1827
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1828
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1829
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1830
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1831
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1832
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1833
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1834
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1835
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1836
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1837
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1838
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1839
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1840
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1841
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1842
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1843
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1844
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1845
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1846
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1847
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1848
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1849
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1850
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1851
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1852
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1853
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1854
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1855

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

theorem blk_35_93_28 : ∀ c, 1792 ≤ c → c < 1856 →
    ((((cfgP ⟨35, by decide⟩ ⟨93, by decide⟩).Ts 0 []).drop (10 * c)).take 10).all
    (fun t => (cfgP ⟨35, by decide⟩ ⟨93, by decide⟩).subT 5 0 [] t == 0) = true := by
  intro c h1 h2
  interval_cases c
  · exact sc_35_93_1792
  · exact sc_35_93_1793
  · exact sc_35_93_1794
  · exact sc_35_93_1795
  · exact sc_35_93_1796
  · exact sc_35_93_1797
  · exact sc_35_93_1798
  · exact sc_35_93_1799
  · exact sc_35_93_1800
  · exact sc_35_93_1801
  · exact sc_35_93_1802
  · exact sc_35_93_1803
  · exact sc_35_93_1804
  · exact sc_35_93_1805
  · exact sc_35_93_1806
  · exact sc_35_93_1807
  · exact sc_35_93_1808
  · exact sc_35_93_1809
  · exact sc_35_93_1810
  · exact sc_35_93_1811
  · exact sc_35_93_1812
  · exact sc_35_93_1813
  · exact sc_35_93_1814
  · exact sc_35_93_1815
  · exact sc_35_93_1816
  · exact sc_35_93_1817
  · exact sc_35_93_1818
  · exact sc_35_93_1819
  · exact sc_35_93_1820
  · exact sc_35_93_1821
  · exact sc_35_93_1822
  · exact sc_35_93_1823
  · exact sc_35_93_1824
  · exact sc_35_93_1825
  · exact sc_35_93_1826
  · exact sc_35_93_1827
  · exact sc_35_93_1828
  · exact sc_35_93_1829
  · exact sc_35_93_1830
  · exact sc_35_93_1831
  · exact sc_35_93_1832
  · exact sc_35_93_1833
  · exact sc_35_93_1834
  · exact sc_35_93_1835
  · exact sc_35_93_1836
  · exact sc_35_93_1837
  · exact sc_35_93_1838
  · exact sc_35_93_1839
  · exact sc_35_93_1840
  · exact sc_35_93_1841
  · exact sc_35_93_1842
  · exact sc_35_93_1843
  · exact sc_35_93_1844
  · exact sc_35_93_1845
  · exact sc_35_93_1846
  · exact sc_35_93_1847
  · exact sc_35_93_1848
  · exact sc_35_93_1849
  · exact sc_35_93_1850
  · exact sc_35_93_1851
  · exact sc_35_93_1852
  · exact sc_35_93_1853
  · exact sc_35_93_1854
  · exact sc_35_93_1855

end CFSG.LeanEval.Ore.Fi23S.Asm
