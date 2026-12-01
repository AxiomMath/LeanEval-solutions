module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1856
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1857
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1858
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1859
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1860
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1861
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1862
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1863
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1864
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1865
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1866
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1867
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1868
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1869
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1870
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1871
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1872
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1873
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1874
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1875
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1876
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1877
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1878
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1879
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1880
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1881
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1882
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1883
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1884
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1885
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1886
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1887
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1888
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1889
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1890
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1891
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1892
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1893
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1894
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1895
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1896
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1897
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1898
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1899
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1900
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1901
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1902
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1903
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1904
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1905
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1906
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1907
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1908
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1909
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1910
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1911
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1912
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1913
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1914
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1915
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1916
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1917
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1918
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1919

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

theorem blk_57_96_29 : ∀ c, 1856 ≤ c → c < 1920 →
    ((((cfgP ⟨57, by decide⟩ ⟨96, by decide⟩).Ts 0 []).drop (10 * c)).take 10).all
    (fun t => (cfgP ⟨57, by decide⟩ ⟨96, by decide⟩).subT 5 0 [] t == 0) = true := by
  intro c h1 h2
  interval_cases c
  · exact sc_57_96_1856
  · exact sc_57_96_1857
  · exact sc_57_96_1858
  · exact sc_57_96_1859
  · exact sc_57_96_1860
  · exact sc_57_96_1861
  · exact sc_57_96_1862
  · exact sc_57_96_1863
  · exact sc_57_96_1864
  · exact sc_57_96_1865
  · exact sc_57_96_1866
  · exact sc_57_96_1867
  · exact sc_57_96_1868
  · exact sc_57_96_1869
  · exact sc_57_96_1870
  · exact sc_57_96_1871
  · exact sc_57_96_1872
  · exact sc_57_96_1873
  · exact sc_57_96_1874
  · exact sc_57_96_1875
  · exact sc_57_96_1876
  · exact sc_57_96_1877
  · exact sc_57_96_1878
  · exact sc_57_96_1879
  · exact sc_57_96_1880
  · exact sc_57_96_1881
  · exact sc_57_96_1882
  · exact sc_57_96_1883
  · exact sc_57_96_1884
  · exact sc_57_96_1885
  · exact sc_57_96_1886
  · exact sc_57_96_1887
  · exact sc_57_96_1888
  · exact sc_57_96_1889
  · exact sc_57_96_1890
  · exact sc_57_96_1891
  · exact sc_57_96_1892
  · exact sc_57_96_1893
  · exact sc_57_96_1894
  · exact sc_57_96_1895
  · exact sc_57_96_1896
  · exact sc_57_96_1897
  · exact sc_57_96_1898
  · exact sc_57_96_1899
  · exact sc_57_96_1900
  · exact sc_57_96_1901
  · exact sc_57_96_1902
  · exact sc_57_96_1903
  · exact sc_57_96_1904
  · exact sc_57_96_1905
  · exact sc_57_96_1906
  · exact sc_57_96_1907
  · exact sc_57_96_1908
  · exact sc_57_96_1909
  · exact sc_57_96_1910
  · exact sc_57_96_1911
  · exact sc_57_96_1912
  · exact sc_57_96_1913
  · exact sc_57_96_1914
  · exact sc_57_96_1915
  · exact sc_57_96_1916
  · exact sc_57_96_1917
  · exact sc_57_96_1918
  · exact sc_57_96_1919

end CFSG.LeanEval.Ore.Fi23S.Asm
