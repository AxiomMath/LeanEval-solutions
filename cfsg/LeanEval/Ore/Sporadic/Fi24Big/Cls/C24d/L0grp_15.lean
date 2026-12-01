module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_600
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_601
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_602
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_603
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_604
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_605
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_606
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_607
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_608
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_609
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_610
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_611
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_612
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_613
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_614
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_615
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_616
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_617
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_618
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_619
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_620
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_621
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_622
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_623
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_624
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_625
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_626
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_627
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_628
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_629
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_630
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_631
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_632
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_633
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_634
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_635
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_636
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_637
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_638
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_639

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C24d_lv0_g15 : ∀ j, 600 ≤ j → j < 640 → (((C24d_cfg.Ts 0 C24d_cfg.E.idC).drop (j * 154)).take 154).all (okT C24d_cfg (C24d_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C24d_lv0_c600
  · exact C24d_lv0_c601
  · exact C24d_lv0_c602
  · exact C24d_lv0_c603
  · exact C24d_lv0_c604
  · exact C24d_lv0_c605
  · exact C24d_lv0_c606
  · exact C24d_lv0_c607
  · exact C24d_lv0_c608
  · exact C24d_lv0_c609
  · exact C24d_lv0_c610
  · exact C24d_lv0_c611
  · exact C24d_lv0_c612
  · exact C24d_lv0_c613
  · exact C24d_lv0_c614
  · exact C24d_lv0_c615
  · exact C24d_lv0_c616
  · exact C24d_lv0_c617
  · exact C24d_lv0_c618
  · exact C24d_lv0_c619
  · exact C24d_lv0_c620
  · exact C24d_lv0_c621
  · exact C24d_lv0_c622
  · exact C24d_lv0_c623
  · exact C24d_lv0_c624
  · exact C24d_lv0_c625
  · exact C24d_lv0_c626
  · exact C24d_lv0_c627
  · exact C24d_lv0_c628
  · exact C24d_lv0_c629
  · exact C24d_lv0_c630
  · exact C24d_lv0_c631
  · exact C24d_lv0_c632
  · exact C24d_lv0_c633
  · exact C24d_lv0_c634
  · exact C24d_lv0_c635
  · exact C24d_lv0_c636
  · exact C24d_lv0_c637
  · exact C24d_lv0_c638
  · exact C24d_lv0_c639

end CFSG.LeanEval.Ore.Fi24S
