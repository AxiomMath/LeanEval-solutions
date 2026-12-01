module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42c.L0_440
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42c.L0_441
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42c.L0_442
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42c.L0_443
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42c.L0_444
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42c.L0_445
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42c.L0_446
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42c.L0_447
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42c.L0_448
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42c.L0_449

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C42c_lv0_g11 : ∀ j, 440 ≤ j → j < 450 → (((C42c_cfg.Ts 0 C42c_cfg.E.idC).drop (j * 683)).take 683).all (okT C42c_cfg (C42c_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C42c_lv0_c440
  · exact C42c_lv0_c441
  · exact C42c_lv0_c442
  · exact C42c_lv0_c443
  · exact C42c_lv0_c444
  · exact C42c_lv0_c445
  · exact C42c_lv0_c446
  · exact C42c_lv0_c447
  · exact C42c_lv0_c448
  · exact C42c_lv0_c449

end CFSG.LeanEval.Ore.Fi24S
