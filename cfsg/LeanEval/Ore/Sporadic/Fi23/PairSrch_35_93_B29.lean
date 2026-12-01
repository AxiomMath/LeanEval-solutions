module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1856
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1857
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1858
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1859
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1860
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1861
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1862
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1863
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1864
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1865
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1866
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1867
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1868
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1869
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1870
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1871
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1872
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1873
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1874
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1875
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1876
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1877
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1878
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1879
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1880
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1881
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1882
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1883
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1884
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1885
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1886
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1887
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1888
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1889
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1890
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1891
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1892
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1893
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1894
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1895
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1896
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1897
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1898
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1899
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1900
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1901
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1902
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1903
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1904
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1905
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1906
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1907
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1908
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1909
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1910
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1911
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1912
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1913
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1914
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1915
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1916
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1917
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1918
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1919

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

theorem blk_35_93_29 : ∀ c, 1856 ≤ c → c < 1920 →
    ((((cfgP ⟨35, by decide⟩ ⟨93, by decide⟩).Ts 0 []).drop (10 * c)).take 10).all
    (fun t => (cfgP ⟨35, by decide⟩ ⟨93, by decide⟩).subT 5 0 [] t == 0) = true := by
  intro c h1 h2
  interval_cases c
  · exact sc_35_93_1856
  · exact sc_35_93_1857
  · exact sc_35_93_1858
  · exact sc_35_93_1859
  · exact sc_35_93_1860
  · exact sc_35_93_1861
  · exact sc_35_93_1862
  · exact sc_35_93_1863
  · exact sc_35_93_1864
  · exact sc_35_93_1865
  · exact sc_35_93_1866
  · exact sc_35_93_1867
  · exact sc_35_93_1868
  · exact sc_35_93_1869
  · exact sc_35_93_1870
  · exact sc_35_93_1871
  · exact sc_35_93_1872
  · exact sc_35_93_1873
  · exact sc_35_93_1874
  · exact sc_35_93_1875
  · exact sc_35_93_1876
  · exact sc_35_93_1877
  · exact sc_35_93_1878
  · exact sc_35_93_1879
  · exact sc_35_93_1880
  · exact sc_35_93_1881
  · exact sc_35_93_1882
  · exact sc_35_93_1883
  · exact sc_35_93_1884
  · exact sc_35_93_1885
  · exact sc_35_93_1886
  · exact sc_35_93_1887
  · exact sc_35_93_1888
  · exact sc_35_93_1889
  · exact sc_35_93_1890
  · exact sc_35_93_1891
  · exact sc_35_93_1892
  · exact sc_35_93_1893
  · exact sc_35_93_1894
  · exact sc_35_93_1895
  · exact sc_35_93_1896
  · exact sc_35_93_1897
  · exact sc_35_93_1898
  · exact sc_35_93_1899
  · exact sc_35_93_1900
  · exact sc_35_93_1901
  · exact sc_35_93_1902
  · exact sc_35_93_1903
  · exact sc_35_93_1904
  · exact sc_35_93_1905
  · exact sc_35_93_1906
  · exact sc_35_93_1907
  · exact sc_35_93_1908
  · exact sc_35_93_1909
  · exact sc_35_93_1910
  · exact sc_35_93_1911
  · exact sc_35_93_1912
  · exact sc_35_93_1913
  · exact sc_35_93_1914
  · exact sc_35_93_1915
  · exact sc_35_93_1916
  · exact sc_35_93_1917
  · exact sc_35_93_1918
  · exact sc_35_93_1919

end CFSG.LeanEval.Ore.Fi23S.Asm
