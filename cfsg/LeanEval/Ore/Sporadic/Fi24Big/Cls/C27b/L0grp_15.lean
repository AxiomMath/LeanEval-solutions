module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27b.L0_600
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27b.L0_601
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27b.L0_602
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27b.L0_603
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27b.L0_604
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27b.L0_605
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27b.L0_606
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27b.L0_607
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27b.L0_608
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27b.L0_609
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27b.L0_610
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27b.L0_611
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27b.L0_612
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27b.L0_613
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27b.L0_614
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27b.L0_615
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27b.L0_616
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27b.L0_617
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27b.L0_618
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27b.L0_619
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27b.L0_620

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C27b_lv0_g15 : ∀ j, 600 ≤ j → j < 621 → (((C27b_cfg.Ts 0 C27b_cfg.E.idC).drop (j * 495)).take 495).all (okT C27b_cfg (C27b_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C27b_lv0_c600
  · exact C27b_lv0_c601
  · exact C27b_lv0_c602
  · exact C27b_lv0_c603
  · exact C27b_lv0_c604
  · exact C27b_lv0_c605
  · exact C27b_lv0_c606
  · exact C27b_lv0_c607
  · exact C27b_lv0_c608
  · exact C27b_lv0_c609
  · exact C27b_lv0_c610
  · exact C27b_lv0_c611
  · exact C27b_lv0_c612
  · exact C27b_lv0_c613
  · exact C27b_lv0_c614
  · exact C27b_lv0_c615
  · exact C27b_lv0_c616
  · exact C27b_lv0_c617
  · exact C27b_lv0_c618
  · exact C27b_lv0_c619
  · exact C27b_lv0_c620

end CFSG.LeanEval.Ore.Fi24S
