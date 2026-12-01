module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21c.L0_520
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21c.L0_521
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21c.L0_522
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21c.L0_523
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21c.L0_524
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21c.L0_525
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21c.L0_526
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21c.L0_527
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21c.L0_528
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21c.L0_529

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C21c_lv0_g13 : ∀ j, 520 ≤ j → j < 530 → (((C21c_cfg.Ts 0 C21c_cfg.E.idC).drop (j * 580)).take 580).all (okT C21c_cfg (C21c_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C21c_lv0_c520
  · exact C21c_lv0_c521
  · exact C21c_lv0_c522
  · exact C21c_lv0_c523
  · exact C21c_lv0_c524
  · exact C21c_lv0_c525
  · exact C21c_lv0_c526
  · exact C21c_lv0_c527
  · exact C21c_lv0_c528
  · exact C21c_lv0_c529

end CFSG.LeanEval.Ore.Fi24S
