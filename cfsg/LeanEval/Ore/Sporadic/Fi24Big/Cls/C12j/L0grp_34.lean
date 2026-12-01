module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1360
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1361
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1362
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1363
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1364
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1365
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1366
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1367
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1368
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1369
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_1370

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C12j_lv0_g34 : ∀ j, 1360 ≤ j → j < 1371 → (((C12j_cfg.Ts 0 C12j_cfg.E.idC).drop (j * 224)).take 224).all (okT C12j_cfg (C12j_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C12j_lv0_c1360
  · exact C12j_lv0_c1361
  · exact C12j_lv0_c1362
  · exact C12j_lv0_c1363
  · exact C12j_lv0_c1364
  · exact C12j_lv0_c1365
  · exact C12j_lv0_c1366
  · exact C12j_lv0_c1367
  · exact C12j_lv0_c1368
  · exact C12j_lv0_c1369
  · exact C12j_lv0_c1370

end CFSG.LeanEval.Ore.Fi24S
