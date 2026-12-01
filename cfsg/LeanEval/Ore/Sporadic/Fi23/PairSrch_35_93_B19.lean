module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1216
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1217
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1218
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1219
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1220
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1221
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1222
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1223
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1224
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1225
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1226
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1227
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1228
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1229
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1230
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1231
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1232
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1233
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1234
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1235
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1236
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1237
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1238
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1239
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1240
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1241
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1242
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1243
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1244
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1245
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1246
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1247
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1248
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1249
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1250
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1251
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1252
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1253
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1254
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1255
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1256
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1257
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1258
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1259
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1260
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1261
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1262
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1263
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1264
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1265
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1266
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1267
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1268
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1269
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1270
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1271
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1272
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1273
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1274
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1275
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1276
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1277
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1278
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_1279

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

theorem blk_35_93_19 : ∀ c, 1216 ≤ c → c < 1280 →
    ((((cfgP ⟨35, by decide⟩ ⟨93, by decide⟩).Ts 0 []).drop (10 * c)).take 10).all
    (fun t => (cfgP ⟨35, by decide⟩ ⟨93, by decide⟩).subT 5 0 [] t == 0) = true := by
  intro c h1 h2
  interval_cases c
  · exact sc_35_93_1216
  · exact sc_35_93_1217
  · exact sc_35_93_1218
  · exact sc_35_93_1219
  · exact sc_35_93_1220
  · exact sc_35_93_1221
  · exact sc_35_93_1222
  · exact sc_35_93_1223
  · exact sc_35_93_1224
  · exact sc_35_93_1225
  · exact sc_35_93_1226
  · exact sc_35_93_1227
  · exact sc_35_93_1228
  · exact sc_35_93_1229
  · exact sc_35_93_1230
  · exact sc_35_93_1231
  · exact sc_35_93_1232
  · exact sc_35_93_1233
  · exact sc_35_93_1234
  · exact sc_35_93_1235
  · exact sc_35_93_1236
  · exact sc_35_93_1237
  · exact sc_35_93_1238
  · exact sc_35_93_1239
  · exact sc_35_93_1240
  · exact sc_35_93_1241
  · exact sc_35_93_1242
  · exact sc_35_93_1243
  · exact sc_35_93_1244
  · exact sc_35_93_1245
  · exact sc_35_93_1246
  · exact sc_35_93_1247
  · exact sc_35_93_1248
  · exact sc_35_93_1249
  · exact sc_35_93_1250
  · exact sc_35_93_1251
  · exact sc_35_93_1252
  · exact sc_35_93_1253
  · exact sc_35_93_1254
  · exact sc_35_93_1255
  · exact sc_35_93_1256
  · exact sc_35_93_1257
  · exact sc_35_93_1258
  · exact sc_35_93_1259
  · exact sc_35_93_1260
  · exact sc_35_93_1261
  · exact sc_35_93_1262
  · exact sc_35_93_1263
  · exact sc_35_93_1264
  · exact sc_35_93_1265
  · exact sc_35_93_1266
  · exact sc_35_93_1267
  · exact sc_35_93_1268
  · exact sc_35_93_1269
  · exact sc_35_93_1270
  · exact sc_35_93_1271
  · exact sc_35_93_1272
  · exact sc_35_93_1273
  · exact sc_35_93_1274
  · exact sc_35_93_1275
  · exact sc_35_93_1276
  · exact sc_35_93_1277
  · exact sc_35_93_1278
  · exact sc_35_93_1279

end CFSG.LeanEval.Ore.Fi23S.Asm
