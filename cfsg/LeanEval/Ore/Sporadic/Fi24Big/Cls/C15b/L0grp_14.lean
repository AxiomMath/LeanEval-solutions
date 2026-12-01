module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_560
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_561
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_562
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_563
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_564
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_565
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_566
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_567
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_568
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_569
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_570
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_571
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_572
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_573
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_574
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_575
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_576
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_577
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_578
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_579
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_580
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_581
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_582
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_583
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_584
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_585
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_586
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_587
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_588
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_589
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_590
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_591
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_592
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_593
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_594
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_595
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_596
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_597
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_598
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_599

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C15b_lv0_g14 : ∀ j, 560 ≤ j → j < 600 → (((C15b_cfg.Ts 0 C15b_cfg.E.idC).drop (j * 411)).take 411).all (okT C15b_cfg (C15b_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C15b_lv0_c560
  · exact C15b_lv0_c561
  · exact C15b_lv0_c562
  · exact C15b_lv0_c563
  · exact C15b_lv0_c564
  · exact C15b_lv0_c565
  · exact C15b_lv0_c566
  · exact C15b_lv0_c567
  · exact C15b_lv0_c568
  · exact C15b_lv0_c569
  · exact C15b_lv0_c570
  · exact C15b_lv0_c571
  · exact C15b_lv0_c572
  · exact C15b_lv0_c573
  · exact C15b_lv0_c574
  · exact C15b_lv0_c575
  · exact C15b_lv0_c576
  · exact C15b_lv0_c577
  · exact C15b_lv0_c578
  · exact C15b_lv0_c579
  · exact C15b_lv0_c580
  · exact C15b_lv0_c581
  · exact C15b_lv0_c582
  · exact C15b_lv0_c583
  · exact C15b_lv0_c584
  · exact C15b_lv0_c585
  · exact C15b_lv0_c586
  · exact C15b_lv0_c587
  · exact C15b_lv0_c588
  · exact C15b_lv0_c589
  · exact C15b_lv0_c590
  · exact C15b_lv0_c591
  · exact C15b_lv0_c592
  · exact C15b_lv0_c593
  · exact C15b_lv0_c594
  · exact C15b_lv0_c595
  · exact C15b_lv0_c596
  · exact C15b_lv0_c597
  · exact C15b_lv0_c598
  · exact C15b_lv0_c599

end CFSG.LeanEval.Ore.Fi24S
