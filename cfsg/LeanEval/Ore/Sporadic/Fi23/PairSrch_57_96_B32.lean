module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2048
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2049
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2050
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2051
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2052
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2053
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2054
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2055
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2056
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2057
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2058
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2059
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2060
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2061
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2062
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2063
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2064
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2065
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2066
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2067
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2068
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2069
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2070
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2071
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2072
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2073
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2074
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2075
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2076
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2077
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2078
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2079
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2080
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2081
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2082
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2083
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2084
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2085
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2086
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2087
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2088
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2089
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2090
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2091
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2092
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2093
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2094
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2095
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2096
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2097
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2098
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2099
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2100
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2101
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2102
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2103
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2104
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2105
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2106
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2107
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2108
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2109
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2110
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_2111

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

theorem blk_57_96_32 : ∀ c, 2048 ≤ c → c < 2112 →
    ((((cfgP ⟨57, by decide⟩ ⟨96, by decide⟩).Ts 0 []).drop (10 * c)).take 10).all
    (fun t => (cfgP ⟨57, by decide⟩ ⟨96, by decide⟩).subT 5 0 [] t == 0) = true := by
  intro c h1 h2
  interval_cases c
  · exact sc_57_96_2048
  · exact sc_57_96_2049
  · exact sc_57_96_2050
  · exact sc_57_96_2051
  · exact sc_57_96_2052
  · exact sc_57_96_2053
  · exact sc_57_96_2054
  · exact sc_57_96_2055
  · exact sc_57_96_2056
  · exact sc_57_96_2057
  · exact sc_57_96_2058
  · exact sc_57_96_2059
  · exact sc_57_96_2060
  · exact sc_57_96_2061
  · exact sc_57_96_2062
  · exact sc_57_96_2063
  · exact sc_57_96_2064
  · exact sc_57_96_2065
  · exact sc_57_96_2066
  · exact sc_57_96_2067
  · exact sc_57_96_2068
  · exact sc_57_96_2069
  · exact sc_57_96_2070
  · exact sc_57_96_2071
  · exact sc_57_96_2072
  · exact sc_57_96_2073
  · exact sc_57_96_2074
  · exact sc_57_96_2075
  · exact sc_57_96_2076
  · exact sc_57_96_2077
  · exact sc_57_96_2078
  · exact sc_57_96_2079
  · exact sc_57_96_2080
  · exact sc_57_96_2081
  · exact sc_57_96_2082
  · exact sc_57_96_2083
  · exact sc_57_96_2084
  · exact sc_57_96_2085
  · exact sc_57_96_2086
  · exact sc_57_96_2087
  · exact sc_57_96_2088
  · exact sc_57_96_2089
  · exact sc_57_96_2090
  · exact sc_57_96_2091
  · exact sc_57_96_2092
  · exact sc_57_96_2093
  · exact sc_57_96_2094
  · exact sc_57_96_2095
  · exact sc_57_96_2096
  · exact sc_57_96_2097
  · exact sc_57_96_2098
  · exact sc_57_96_2099
  · exact sc_57_96_2100
  · exact sc_57_96_2101
  · exact sc_57_96_2102
  · exact sc_57_96_2103
  · exact sc_57_96_2104
  · exact sc_57_96_2105
  · exact sc_57_96_2106
  · exact sc_57_96_2107
  · exact sc_57_96_2108
  · exact sc_57_96_2109
  · exact sc_57_96_2110
  · exact sc_57_96_2111

end CFSG.LeanEval.Ore.Fi23S.Asm
