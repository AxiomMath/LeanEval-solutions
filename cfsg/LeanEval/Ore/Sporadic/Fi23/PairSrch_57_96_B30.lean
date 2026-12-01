module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1920
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1921
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1922
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1923
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1924
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1925
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1926
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1927
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1928
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1929
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1930
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1931
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1932
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1933
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1934
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1935
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1936
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1937
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1938
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1939
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1940
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1941
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1942
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1943
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1944
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1945
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1946
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1947
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1948
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1949
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1950
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1951
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1952
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1953
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1954
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1955
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1956
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1957
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1958
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1959
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1960
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1961
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1962
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1963
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1964
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1965
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1966
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1967
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1968
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1969
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1970
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1971
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1972
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1973
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1974
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1975
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1976
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1977
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1978
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1979
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1980
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1981
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1982
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1983

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

theorem blk_57_96_30 : ∀ c, 1920 ≤ c → c < 1984 →
    ((((cfgP ⟨57, by decide⟩ ⟨96, by decide⟩).Ts 0 []).drop (10 * c)).take 10).all
    (fun t => (cfgP ⟨57, by decide⟩ ⟨96, by decide⟩).subT 5 0 [] t == 0) = true := by
  intro c h1 h2
  interval_cases c
  · exact sc_57_96_1920
  · exact sc_57_96_1921
  · exact sc_57_96_1922
  · exact sc_57_96_1923
  · exact sc_57_96_1924
  · exact sc_57_96_1925
  · exact sc_57_96_1926
  · exact sc_57_96_1927
  · exact sc_57_96_1928
  · exact sc_57_96_1929
  · exact sc_57_96_1930
  · exact sc_57_96_1931
  · exact sc_57_96_1932
  · exact sc_57_96_1933
  · exact sc_57_96_1934
  · exact sc_57_96_1935
  · exact sc_57_96_1936
  · exact sc_57_96_1937
  · exact sc_57_96_1938
  · exact sc_57_96_1939
  · exact sc_57_96_1940
  · exact sc_57_96_1941
  · exact sc_57_96_1942
  · exact sc_57_96_1943
  · exact sc_57_96_1944
  · exact sc_57_96_1945
  · exact sc_57_96_1946
  · exact sc_57_96_1947
  · exact sc_57_96_1948
  · exact sc_57_96_1949
  · exact sc_57_96_1950
  · exact sc_57_96_1951
  · exact sc_57_96_1952
  · exact sc_57_96_1953
  · exact sc_57_96_1954
  · exact sc_57_96_1955
  · exact sc_57_96_1956
  · exact sc_57_96_1957
  · exact sc_57_96_1958
  · exact sc_57_96_1959
  · exact sc_57_96_1960
  · exact sc_57_96_1961
  · exact sc_57_96_1962
  · exact sc_57_96_1963
  · exact sc_57_96_1964
  · exact sc_57_96_1965
  · exact sc_57_96_1966
  · exact sc_57_96_1967
  · exact sc_57_96_1968
  · exact sc_57_96_1969
  · exact sc_57_96_1970
  · exact sc_57_96_1971
  · exact sc_57_96_1972
  · exact sc_57_96_1973
  · exact sc_57_96_1974
  · exact sc_57_96_1975
  · exact sc_57_96_1976
  · exact sc_57_96_1977
  · exact sc_57_96_1978
  · exact sc_57_96_1979
  · exact sc_57_96_1980
  · exact sc_57_96_1981
  · exact sc_57_96_1982
  · exact sc_57_96_1983

end CFSG.LeanEval.Ore.Fi23S.Asm
