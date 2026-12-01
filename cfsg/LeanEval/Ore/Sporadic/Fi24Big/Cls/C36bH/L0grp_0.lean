module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L0_0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L0_1
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L0_2

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C36bH_lv0_g0 : ∀ j, 0 ≤ j → j < 3 → (((C36bH_cfg.Ts 0 C36bH_cfg.E.idC).drop (j * 241)).take 241).all (okT C36bH_cfg (C36bH_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C36bH_lv0_c0
  · exact C36bH_lv0_c1
  · exact C36bH_lv0_c2

end CFSG.LeanEval.Ore.Fi24S
