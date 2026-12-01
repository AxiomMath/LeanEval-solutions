module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_1640
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_1641

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C27c_lv0_g41 : ∀ j, 1640 ≤ j → j < 1642 → (((C27c_cfg.Ts 0 C27c_cfg.E.idC).drop (j * 187)).take 187).all (okT C27c_cfg (C27c_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C27c_lv0_c1640
  · exact C27c_lv0_c1641

end CFSG.LeanEval.Ore.Fi24S
