module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1088
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1089
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1090
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1091
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1092
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1093
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1094
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1095
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1096
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1097
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1098
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1099
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1100
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1101
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1102
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1103
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1104
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1105
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1106
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1107
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1108
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1109
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1110
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1111
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1112
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1113
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1114
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1115
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1116
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1117
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1118
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1119
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1120
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1121
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1122
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1123
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1124
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1125
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1126
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1127
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1128
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1129
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1130
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1131
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1132
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1133
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1134
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1135
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1136
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1137
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1138
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1139
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1140
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1141
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1142
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1143
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1144
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1145
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1146
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1147
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1148
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1149
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1150
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1151

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

theorem blk_57_96_17 : ∀ c, 1088 ≤ c → c < 1152 →
    ((((cfgP ⟨57, by decide⟩ ⟨96, by decide⟩).Ts 0 []).drop (10 * c)).take 10).all
    (fun t => (cfgP ⟨57, by decide⟩ ⟨96, by decide⟩).subT 5 0 [] t == 0) = true := by
  intro c h1 h2
  interval_cases c
  · exact sc_57_96_1088
  · exact sc_57_96_1089
  · exact sc_57_96_1090
  · exact sc_57_96_1091
  · exact sc_57_96_1092
  · exact sc_57_96_1093
  · exact sc_57_96_1094
  · exact sc_57_96_1095
  · exact sc_57_96_1096
  · exact sc_57_96_1097
  · exact sc_57_96_1098
  · exact sc_57_96_1099
  · exact sc_57_96_1100
  · exact sc_57_96_1101
  · exact sc_57_96_1102
  · exact sc_57_96_1103
  · exact sc_57_96_1104
  · exact sc_57_96_1105
  · exact sc_57_96_1106
  · exact sc_57_96_1107
  · exact sc_57_96_1108
  · exact sc_57_96_1109
  · exact sc_57_96_1110
  · exact sc_57_96_1111
  · exact sc_57_96_1112
  · exact sc_57_96_1113
  · exact sc_57_96_1114
  · exact sc_57_96_1115
  · exact sc_57_96_1116
  · exact sc_57_96_1117
  · exact sc_57_96_1118
  · exact sc_57_96_1119
  · exact sc_57_96_1120
  · exact sc_57_96_1121
  · exact sc_57_96_1122
  · exact sc_57_96_1123
  · exact sc_57_96_1124
  · exact sc_57_96_1125
  · exact sc_57_96_1126
  · exact sc_57_96_1127
  · exact sc_57_96_1128
  · exact sc_57_96_1129
  · exact sc_57_96_1130
  · exact sc_57_96_1131
  · exact sc_57_96_1132
  · exact sc_57_96_1133
  · exact sc_57_96_1134
  · exact sc_57_96_1135
  · exact sc_57_96_1136
  · exact sc_57_96_1137
  · exact sc_57_96_1138
  · exact sc_57_96_1139
  · exact sc_57_96_1140
  · exact sc_57_96_1141
  · exact sc_57_96_1142
  · exact sc_57_96_1143
  · exact sc_57_96_1144
  · exact sc_57_96_1145
  · exact sc_57_96_1146
  · exact sc_57_96_1147
  · exact sc_57_96_1148
  · exact sc_57_96_1149
  · exact sc_57_96_1150
  · exact sc_57_96_1151

end CFSG.LeanEval.Ore.Fi23S.Asm
