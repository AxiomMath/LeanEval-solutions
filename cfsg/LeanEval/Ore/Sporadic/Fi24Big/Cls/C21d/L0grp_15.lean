module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21d.L0_600
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21d.L0_601
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21d.L0_602
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21d.L0_603
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21d.L0_604
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21d.L0_605
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21d.L0_606
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21d.L0_607
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21d.L0_608
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21d.L0_609
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21d.L0_610
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21d.L0_611
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21d.L0_612
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21d.L0_613
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21d.L0_614
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21d.L0_615

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C21d_lv0_g15 : ∀ j, 600 ≤ j → j < 616 → (((C21d_cfg.Ts 0 C21d_cfg.E.idC).drop (j * 499)).take 499).all (okT C21d_cfg (C21d_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C21d_lv0_c600
  · exact C21d_lv0_c601
  · exact C21d_lv0_c602
  · exact C21d_lv0_c603
  · exact C21d_lv0_c604
  · exact C21d_lv0_c605
  · exact C21d_lv0_c606
  · exact C21d_lv0_c607
  · exact C21d_lv0_c608
  · exact C21d_lv0_c609
  · exact C21d_lv0_c610
  · exact C21d_lv0_c611
  · exact C21d_lv0_c612
  · exact C21d_lv0_c613
  · exact C21d_lv0_c614
  · exact C21d_lv0_c615

end CFSG.LeanEval.Ore.Fi24S
