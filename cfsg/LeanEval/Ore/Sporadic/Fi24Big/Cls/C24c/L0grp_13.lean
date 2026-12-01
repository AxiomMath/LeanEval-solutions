module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_520
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L0_521

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C24c_lv0_g13 : ∀ j, 520 ≤ j → j < 522 → (((C24c_cfg.Ts 0 C24c_cfg.E.idC).drop (j * 588)).take 588).all (okT C24c_cfg (C24c_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C24c_lv0_c520
  · exact C24c_lv0_c521

end CFSG.LeanEval.Ore.Fi24S
