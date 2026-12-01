module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1024
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1025
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1026
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1027
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1028
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1029
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1030
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1031
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1032
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1033
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1034
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1035
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1036
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1037
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1038
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1039
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1040
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1041
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1042
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1043
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1044
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1045
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1046
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1047
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1048
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1049
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1050
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1051
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1052
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1053
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1054
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1055
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1056
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1057
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1058
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1059
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1060
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1061
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1062
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1063
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1064
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1065
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1066
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1067
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1068
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1069
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1070
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1071
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1072
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1073
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1074
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1075
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1076
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1077
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1078
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1079
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1080
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1081
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1082
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1083
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1084
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1085
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1086
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1087

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

theorem blk_57_96_16 : ∀ c, 1024 ≤ c → c < 1088 →
    ((((cfgP ⟨57, by decide⟩ ⟨96, by decide⟩).Ts 0 []).drop (10 * c)).take 10).all
    (fun t => (cfgP ⟨57, by decide⟩ ⟨96, by decide⟩).subT 5 0 [] t == 0) = true := by
  intro c h1 h2
  interval_cases c
  · exact sc_57_96_1024
  · exact sc_57_96_1025
  · exact sc_57_96_1026
  · exact sc_57_96_1027
  · exact sc_57_96_1028
  · exact sc_57_96_1029
  · exact sc_57_96_1030
  · exact sc_57_96_1031
  · exact sc_57_96_1032
  · exact sc_57_96_1033
  · exact sc_57_96_1034
  · exact sc_57_96_1035
  · exact sc_57_96_1036
  · exact sc_57_96_1037
  · exact sc_57_96_1038
  · exact sc_57_96_1039
  · exact sc_57_96_1040
  · exact sc_57_96_1041
  · exact sc_57_96_1042
  · exact sc_57_96_1043
  · exact sc_57_96_1044
  · exact sc_57_96_1045
  · exact sc_57_96_1046
  · exact sc_57_96_1047
  · exact sc_57_96_1048
  · exact sc_57_96_1049
  · exact sc_57_96_1050
  · exact sc_57_96_1051
  · exact sc_57_96_1052
  · exact sc_57_96_1053
  · exact sc_57_96_1054
  · exact sc_57_96_1055
  · exact sc_57_96_1056
  · exact sc_57_96_1057
  · exact sc_57_96_1058
  · exact sc_57_96_1059
  · exact sc_57_96_1060
  · exact sc_57_96_1061
  · exact sc_57_96_1062
  · exact sc_57_96_1063
  · exact sc_57_96_1064
  · exact sc_57_96_1065
  · exact sc_57_96_1066
  · exact sc_57_96_1067
  · exact sc_57_96_1068
  · exact sc_57_96_1069
  · exact sc_57_96_1070
  · exact sc_57_96_1071
  · exact sc_57_96_1072
  · exact sc_57_96_1073
  · exact sc_57_96_1074
  · exact sc_57_96_1075
  · exact sc_57_96_1076
  · exact sc_57_96_1077
  · exact sc_57_96_1078
  · exact sc_57_96_1079
  · exact sc_57_96_1080
  · exact sc_57_96_1081
  · exact sc_57_96_1082
  · exact sc_57_96_1083
  · exact sc_57_96_1084
  · exact sc_57_96_1085
  · exact sc_57_96_1086
  · exact sc_57_96_1087

end CFSG.LeanEval.Ore.Fi23S.Asm
