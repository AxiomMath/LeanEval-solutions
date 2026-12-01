module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1152
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1153
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1154
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1155
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1156
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1157
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1158
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1159
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1160
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1161
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1162
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1163
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1164
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1165
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1166
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1167
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1168
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1169
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1170
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1171
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1172
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1173
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1174
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1175
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1176
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1177
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1178
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1179
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1180
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1181
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1182
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1183
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1184
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1185
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1186
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1187
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1188
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1189
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1190
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1191
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1192
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1193
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1194
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1195
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1196
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1197
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1198
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1199
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1200
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1201
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1202
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1203
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1204
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1205
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1206
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1207
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1208
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1209
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1210
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1211
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1212
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1213
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1214
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1215

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

theorem blk_35_93_18 : ∀ c, 1152 ≤ c → c < 1216 →
    ((((cfgP ⟨35, by decide⟩ ⟨93, by decide⟩).Ts 0 []).drop (10 * c)).take 10).all
    (fun t => (cfgP ⟨35, by decide⟩ ⟨93, by decide⟩).subT 5 0 [] t == 0) = true := by
  intro c h1 h2
  interval_cases c
  · exact sc_35_93_1152
  · exact sc_35_93_1153
  · exact sc_35_93_1154
  · exact sc_35_93_1155
  · exact sc_35_93_1156
  · exact sc_35_93_1157
  · exact sc_35_93_1158
  · exact sc_35_93_1159
  · exact sc_35_93_1160
  · exact sc_35_93_1161
  · exact sc_35_93_1162
  · exact sc_35_93_1163
  · exact sc_35_93_1164
  · exact sc_35_93_1165
  · exact sc_35_93_1166
  · exact sc_35_93_1167
  · exact sc_35_93_1168
  · exact sc_35_93_1169
  · exact sc_35_93_1170
  · exact sc_35_93_1171
  · exact sc_35_93_1172
  · exact sc_35_93_1173
  · exact sc_35_93_1174
  · exact sc_35_93_1175
  · exact sc_35_93_1176
  · exact sc_35_93_1177
  · exact sc_35_93_1178
  · exact sc_35_93_1179
  · exact sc_35_93_1180
  · exact sc_35_93_1181
  · exact sc_35_93_1182
  · exact sc_35_93_1183
  · exact sc_35_93_1184
  · exact sc_35_93_1185
  · exact sc_35_93_1186
  · exact sc_35_93_1187
  · exact sc_35_93_1188
  · exact sc_35_93_1189
  · exact sc_35_93_1190
  · exact sc_35_93_1191
  · exact sc_35_93_1192
  · exact sc_35_93_1193
  · exact sc_35_93_1194
  · exact sc_35_93_1195
  · exact sc_35_93_1196
  · exact sc_35_93_1197
  · exact sc_35_93_1198
  · exact sc_35_93_1199
  · exact sc_35_93_1200
  · exact sc_35_93_1201
  · exact sc_35_93_1202
  · exact sc_35_93_1203
  · exact sc_35_93_1204
  · exact sc_35_93_1205
  · exact sc_35_93_1206
  · exact sc_35_93_1207
  · exact sc_35_93_1208
  · exact sc_35_93_1209
  · exact sc_35_93_1210
  · exact sc_35_93_1211
  · exact sc_35_93_1212
  · exact sc_35_93_1213
  · exact sc_35_93_1214
  · exact sc_35_93_1215

end CFSG.LeanEval.Ore.Fi23S.Asm
