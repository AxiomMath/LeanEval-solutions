module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1216
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1217
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1218
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1219
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1220
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1221
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1222
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1223
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1224
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1225
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1226
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1227
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1228
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1229
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1230
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1231
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1232
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1233
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1234
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1235
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1236
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1237
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1238
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1239
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1240
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1241
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1242
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1243
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1244
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1245
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1246
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1247
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1248
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1249
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1250
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1251
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1252
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1253
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1254
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1255
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1256
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1257
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1258
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1259
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1260
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1261
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1262
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1263
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1264
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1265
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1266
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1267
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1268
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1269
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1270
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1271
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1272
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1273
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1274
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1275
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1276
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1277
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1278
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_1279

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

theorem blk_57_96_19 : ∀ c, 1216 ≤ c → c < 1280 →
    ((((cfgP ⟨57, by decide⟩ ⟨96, by decide⟩).Ts 0 []).drop (10 * c)).take 10).all
    (fun t => (cfgP ⟨57, by decide⟩ ⟨96, by decide⟩).subT 5 0 [] t == 0) = true := by
  intro c h1 h2
  interval_cases c
  · exact sc_57_96_1216
  · exact sc_57_96_1217
  · exact sc_57_96_1218
  · exact sc_57_96_1219
  · exact sc_57_96_1220
  · exact sc_57_96_1221
  · exact sc_57_96_1222
  · exact sc_57_96_1223
  · exact sc_57_96_1224
  · exact sc_57_96_1225
  · exact sc_57_96_1226
  · exact sc_57_96_1227
  · exact sc_57_96_1228
  · exact sc_57_96_1229
  · exact sc_57_96_1230
  · exact sc_57_96_1231
  · exact sc_57_96_1232
  · exact sc_57_96_1233
  · exact sc_57_96_1234
  · exact sc_57_96_1235
  · exact sc_57_96_1236
  · exact sc_57_96_1237
  · exact sc_57_96_1238
  · exact sc_57_96_1239
  · exact sc_57_96_1240
  · exact sc_57_96_1241
  · exact sc_57_96_1242
  · exact sc_57_96_1243
  · exact sc_57_96_1244
  · exact sc_57_96_1245
  · exact sc_57_96_1246
  · exact sc_57_96_1247
  · exact sc_57_96_1248
  · exact sc_57_96_1249
  · exact sc_57_96_1250
  · exact sc_57_96_1251
  · exact sc_57_96_1252
  · exact sc_57_96_1253
  · exact sc_57_96_1254
  · exact sc_57_96_1255
  · exact sc_57_96_1256
  · exact sc_57_96_1257
  · exact sc_57_96_1258
  · exact sc_57_96_1259
  · exact sc_57_96_1260
  · exact sc_57_96_1261
  · exact sc_57_96_1262
  · exact sc_57_96_1263
  · exact sc_57_96_1264
  · exact sc_57_96_1265
  · exact sc_57_96_1266
  · exact sc_57_96_1267
  · exact sc_57_96_1268
  · exact sc_57_96_1269
  · exact sc_57_96_1270
  · exact sc_57_96_1271
  · exact sc_57_96_1272
  · exact sc_57_96_1273
  · exact sc_57_96_1274
  · exact sc_57_96_1275
  · exact sc_57_96_1276
  · exact sc_57_96_1277
  · exact sc_57_96_1278
  · exact sc_57_96_1279

end CFSG.LeanEval.Ore.Fi23S.Asm
