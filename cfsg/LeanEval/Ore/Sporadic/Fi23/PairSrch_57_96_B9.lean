module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_576
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_577
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_578
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_579
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_580
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_581
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_582
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_583
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_584
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_585
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_586
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_587
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_588
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_589
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_590
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_591
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_592
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_593
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_594
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_595
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_596
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_597
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_598
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_599
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_600
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_601
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_602
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_603
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_604
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_605
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_606
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_607
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_608
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_609
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_610
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_611
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_612
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_613
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_614
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_615
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_616
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_617
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_618
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_619
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_620
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_621
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_622
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_623
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_624
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_625
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_626
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_627
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_628
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_629
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_630
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_631
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_632
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_633
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_634
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_635
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_636
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_637
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_638
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_639

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

theorem blk_57_96_9 : ∀ c, 576 ≤ c → c < 640 →
    ((((cfgP ⟨57, by decide⟩ ⟨96, by decide⟩).Ts 0 []).drop (10 * c)).take 10).all
    (fun t => (cfgP ⟨57, by decide⟩ ⟨96, by decide⟩).subT 5 0 [] t == 0) = true := by
  intro c h1 h2
  interval_cases c
  · exact sc_57_96_576
  · exact sc_57_96_577
  · exact sc_57_96_578
  · exact sc_57_96_579
  · exact sc_57_96_580
  · exact sc_57_96_581
  · exact sc_57_96_582
  · exact sc_57_96_583
  · exact sc_57_96_584
  · exact sc_57_96_585
  · exact sc_57_96_586
  · exact sc_57_96_587
  · exact sc_57_96_588
  · exact sc_57_96_589
  · exact sc_57_96_590
  · exact sc_57_96_591
  · exact sc_57_96_592
  · exact sc_57_96_593
  · exact sc_57_96_594
  · exact sc_57_96_595
  · exact sc_57_96_596
  · exact sc_57_96_597
  · exact sc_57_96_598
  · exact sc_57_96_599
  · exact sc_57_96_600
  · exact sc_57_96_601
  · exact sc_57_96_602
  · exact sc_57_96_603
  · exact sc_57_96_604
  · exact sc_57_96_605
  · exact sc_57_96_606
  · exact sc_57_96_607
  · exact sc_57_96_608
  · exact sc_57_96_609
  · exact sc_57_96_610
  · exact sc_57_96_611
  · exact sc_57_96_612
  · exact sc_57_96_613
  · exact sc_57_96_614
  · exact sc_57_96_615
  · exact sc_57_96_616
  · exact sc_57_96_617
  · exact sc_57_96_618
  · exact sc_57_96_619
  · exact sc_57_96_620
  · exact sc_57_96_621
  · exact sc_57_96_622
  · exact sc_57_96_623
  · exact sc_57_96_624
  · exact sc_57_96_625
  · exact sc_57_96_626
  · exact sc_57_96_627
  · exact sc_57_96_628
  · exact sc_57_96_629
  · exact sc_57_96_630
  · exact sc_57_96_631
  · exact sc_57_96_632
  · exact sc_57_96_633
  · exact sc_57_96_634
  · exact sc_57_96_635
  · exact sc_57_96_636
  · exact sc_57_96_637
  · exact sc_57_96_638
  · exact sc_57_96_639

end CFSG.LeanEval.Ore.Fi23S.Asm
