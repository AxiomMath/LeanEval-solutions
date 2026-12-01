module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33b.L0_440
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33b.L0_441
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33b.L0_442

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C33b_lv0_g11 : ∀ j, 440 ≤ j → j < 443 → (((C33b_cfg.Ts 0 C33b_cfg.E.idC).drop (j * 694)).take 694).all (okT C33b_cfg (C33b_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C33b_lv0_c440
  · exact C33b_lv0_c441
  · exact C33b_lv0_c442

end CFSG.LeanEval.Ore.Fi24S
