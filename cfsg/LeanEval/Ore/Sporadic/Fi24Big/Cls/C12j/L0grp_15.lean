module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_600
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_601
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_602
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_603
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_604
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_605
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_606
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_607
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_608
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_609
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_610
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_611
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_612
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_613
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_614
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_615
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_616
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_617
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_618
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_619
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_620
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_621
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_622
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_623
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_624
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_625
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_626
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_627
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_628
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_629
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_630
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_631
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_632
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_633
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_634
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_635
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_636
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_637
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_638
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_639

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C12j_lv0_g15 : ∀ j, 600 ≤ j → j < 640 → (((C12j_cfg.Ts 0 C12j_cfg.E.idC).drop (j * 224)).take 224).all (okT C12j_cfg (C12j_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C12j_lv0_c600
  · exact C12j_lv0_c601
  · exact C12j_lv0_c602
  · exact C12j_lv0_c603
  · exact C12j_lv0_c604
  · exact C12j_lv0_c605
  · exact C12j_lv0_c606
  · exact C12j_lv0_c607
  · exact C12j_lv0_c608
  · exact C12j_lv0_c609
  · exact C12j_lv0_c610
  · exact C12j_lv0_c611
  · exact C12j_lv0_c612
  · exact C12j_lv0_c613
  · exact C12j_lv0_c614
  · exact C12j_lv0_c615
  · exact C12j_lv0_c616
  · exact C12j_lv0_c617
  · exact C12j_lv0_c618
  · exact C12j_lv0_c619
  · exact C12j_lv0_c620
  · exact C12j_lv0_c621
  · exact C12j_lv0_c622
  · exact C12j_lv0_c623
  · exact C12j_lv0_c624
  · exact C12j_lv0_c625
  · exact C12j_lv0_c626
  · exact C12j_lv0_c627
  · exact C12j_lv0_c628
  · exact C12j_lv0_c629
  · exact C12j_lv0_c630
  · exact C12j_lv0_c631
  · exact C12j_lv0_c632
  · exact C12j_lv0_c633
  · exact C12j_lv0_c634
  · exact C12j_lv0_c635
  · exact C12j_lv0_c636
  · exact C12j_lv0_c637
  · exact C12j_lv0_c638
  · exact C12j_lv0_c639

end CFSG.LeanEval.Ore.Fi24S
