module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_960
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_961
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_962
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_963
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_964
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_965
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_966
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_967
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_968
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_969
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_970
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_971
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_972
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_973
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_974
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_975
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_976
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_977
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_978
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_979
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_980
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_981
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_982
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_983
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_984
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_985
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_986
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_987
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_988
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_989
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_990
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_991
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_992
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_993
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_994
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_995
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_996
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_997
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_998
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_999
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1000
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1001
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1002
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1003
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1004
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1005
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1006
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1007
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1008
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1009
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1010
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1011
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1012
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1013
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1014
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1015
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1016
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1017
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1018
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1019
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1020
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1021
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1022
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1023

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

theorem blk_57_96_15 : ∀ c, 960 ≤ c → c < 1024 →
    ((((cfgP ⟨57, by decide⟩ ⟨96, by decide⟩).Ts 0 []).drop (10 * c)).take 10).all
    (fun t => (cfgP ⟨57, by decide⟩ ⟨96, by decide⟩).subT 5 0 [] t == 0) = true := by
  intro c h1 h2
  interval_cases c
  · exact sc_57_96_960
  · exact sc_57_96_961
  · exact sc_57_96_962
  · exact sc_57_96_963
  · exact sc_57_96_964
  · exact sc_57_96_965
  · exact sc_57_96_966
  · exact sc_57_96_967
  · exact sc_57_96_968
  · exact sc_57_96_969
  · exact sc_57_96_970
  · exact sc_57_96_971
  · exact sc_57_96_972
  · exact sc_57_96_973
  · exact sc_57_96_974
  · exact sc_57_96_975
  · exact sc_57_96_976
  · exact sc_57_96_977
  · exact sc_57_96_978
  · exact sc_57_96_979
  · exact sc_57_96_980
  · exact sc_57_96_981
  · exact sc_57_96_982
  · exact sc_57_96_983
  · exact sc_57_96_984
  · exact sc_57_96_985
  · exact sc_57_96_986
  · exact sc_57_96_987
  · exact sc_57_96_988
  · exact sc_57_96_989
  · exact sc_57_96_990
  · exact sc_57_96_991
  · exact sc_57_96_992
  · exact sc_57_96_993
  · exact sc_57_96_994
  · exact sc_57_96_995
  · exact sc_57_96_996
  · exact sc_57_96_997
  · exact sc_57_96_998
  · exact sc_57_96_999
  · exact sc_57_96_1000
  · exact sc_57_96_1001
  · exact sc_57_96_1002
  · exact sc_57_96_1003
  · exact sc_57_96_1004
  · exact sc_57_96_1005
  · exact sc_57_96_1006
  · exact sc_57_96_1007
  · exact sc_57_96_1008
  · exact sc_57_96_1009
  · exact sc_57_96_1010
  · exact sc_57_96_1011
  · exact sc_57_96_1012
  · exact sc_57_96_1013
  · exact sc_57_96_1014
  · exact sc_57_96_1015
  · exact sc_57_96_1016
  · exact sc_57_96_1017
  · exact sc_57_96_1018
  · exact sc_57_96_1019
  · exact sc_57_96_1020
  · exact sc_57_96_1021
  · exact sc_57_96_1022
  · exact sc_57_96_1023

end CFSG.LeanEval.Ore.Fi23S.Asm
