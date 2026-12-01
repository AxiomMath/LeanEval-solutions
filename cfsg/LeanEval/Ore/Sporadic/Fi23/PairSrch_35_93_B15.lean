module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_960
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_961
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_962
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_963
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_964
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_965
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_966
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_967
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_968
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_969
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_970
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_971
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_972
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_973
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_974
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_975
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_976
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_977
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_978
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_979
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_980
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_981
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_982
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_983
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_984
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_985
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_986
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_987
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_988
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_989
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_990
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_991
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_992
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_993
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_994
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_995
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_996
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_997
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_998
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_999
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1000
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1001
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1002
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1003
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1004
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1005
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1006
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1007
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1008
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1009
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1010
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1011
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1012
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1013
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1014
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1015
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1016
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1017
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1018
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1019
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1020
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1021
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1022
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1023

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

theorem blk_35_93_15 : ∀ c, 960 ≤ c → c < 1024 →
    ((((cfgP ⟨35, by decide⟩ ⟨93, by decide⟩).Ts 0 []).drop (10 * c)).take 10).all
    (fun t => (cfgP ⟨35, by decide⟩ ⟨93, by decide⟩).subT 5 0 [] t == 0) = true := by
  intro c h1 h2
  interval_cases c
  · exact sc_35_93_960
  · exact sc_35_93_961
  · exact sc_35_93_962
  · exact sc_35_93_963
  · exact sc_35_93_964
  · exact sc_35_93_965
  · exact sc_35_93_966
  · exact sc_35_93_967
  · exact sc_35_93_968
  · exact sc_35_93_969
  · exact sc_35_93_970
  · exact sc_35_93_971
  · exact sc_35_93_972
  · exact sc_35_93_973
  · exact sc_35_93_974
  · exact sc_35_93_975
  · exact sc_35_93_976
  · exact sc_35_93_977
  · exact sc_35_93_978
  · exact sc_35_93_979
  · exact sc_35_93_980
  · exact sc_35_93_981
  · exact sc_35_93_982
  · exact sc_35_93_983
  · exact sc_35_93_984
  · exact sc_35_93_985
  · exact sc_35_93_986
  · exact sc_35_93_987
  · exact sc_35_93_988
  · exact sc_35_93_989
  · exact sc_35_93_990
  · exact sc_35_93_991
  · exact sc_35_93_992
  · exact sc_35_93_993
  · exact sc_35_93_994
  · exact sc_35_93_995
  · exact sc_35_93_996
  · exact sc_35_93_997
  · exact sc_35_93_998
  · exact sc_35_93_999
  · exact sc_35_93_1000
  · exact sc_35_93_1001
  · exact sc_35_93_1002
  · exact sc_35_93_1003
  · exact sc_35_93_1004
  · exact sc_35_93_1005
  · exact sc_35_93_1006
  · exact sc_35_93_1007
  · exact sc_35_93_1008
  · exact sc_35_93_1009
  · exact sc_35_93_1010
  · exact sc_35_93_1011
  · exact sc_35_93_1012
  · exact sc_35_93_1013
  · exact sc_35_93_1014
  · exact sc_35_93_1015
  · exact sc_35_93_1016
  · exact sc_35_93_1017
  · exact sc_35_93_1018
  · exact sc_35_93_1019
  · exact sc_35_93_1020
  · exact sc_35_93_1021
  · exact sc_35_93_1022
  · exact sc_35_93_1023

end CFSG.LeanEval.Ore.Fi23S.Asm
