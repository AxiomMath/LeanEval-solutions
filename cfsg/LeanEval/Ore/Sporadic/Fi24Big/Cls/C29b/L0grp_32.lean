module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_1280
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_1281
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_1282
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_1283
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_1284
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_1285
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_1286
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_1287
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_1288
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_1289
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_1290
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_1291
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_1292
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_1293
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_1294
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_1295
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_1296
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_1297
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_1298
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_1299
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_1300
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_1301
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_1302
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_1303
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_1304
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_1305
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_1306

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C29b_lv0_g32 : ∀ j, 1280 ≤ j → j < 1307 → (((C29b_cfg.Ts 0 C29b_cfg.E.idC).drop (j * 235)).take 235).all (okT C29b_cfg (C29b_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C29b_lv0_c1280
  · exact C29b_lv0_c1281
  · exact C29b_lv0_c1282
  · exact C29b_lv0_c1283
  · exact C29b_lv0_c1284
  · exact C29b_lv0_c1285
  · exact C29b_lv0_c1286
  · exact C29b_lv0_c1287
  · exact C29b_lv0_c1288
  · exact C29b_lv0_c1289
  · exact C29b_lv0_c1290
  · exact C29b_lv0_c1291
  · exact C29b_lv0_c1292
  · exact C29b_lv0_c1293
  · exact C29b_lv0_c1294
  · exact C29b_lv0_c1295
  · exact C29b_lv0_c1296
  · exact C29b_lv0_c1297
  · exact C29b_lv0_c1298
  · exact C29b_lv0_c1299
  · exact C29b_lv0_c1300
  · exact C29b_lv0_c1301
  · exact C29b_lv0_c1302
  · exact C29b_lv0_c1303
  · exact C29b_lv0_c1304
  · exact C29b_lv0_c1305
  · exact C29b_lv0_c1306

end CFSG.LeanEval.Ore.Fi24S
