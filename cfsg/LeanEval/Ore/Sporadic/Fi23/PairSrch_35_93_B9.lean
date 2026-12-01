module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_576
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_577
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_578
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_579
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_580
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_581
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_582
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_583
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_584
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_585
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_586
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_587
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_588
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_589
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_590
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_591
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_592
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_593
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_594
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_595
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_596
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_597
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_598
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_599
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_600
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_601
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_602
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_603
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_604
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_605
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_606
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_607
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_608
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_609
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_610
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_611
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_612
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_613
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_614
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_615
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_616
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_617
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_618
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_619
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_620
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_621
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_622
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_623
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_624
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_625
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_626
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_627
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_628
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_629
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_630
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_631
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_632
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_633
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_634
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_635
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_636
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_637
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_638
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_639

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

theorem blk_35_93_9 : ∀ c, 576 ≤ c → c < 640 →
    ((((cfgP ⟨35, by decide⟩ ⟨93, by decide⟩).Ts 0 []).drop (10 * c)).take 10).all
    (fun t => (cfgP ⟨35, by decide⟩ ⟨93, by decide⟩).subT 5 0 [] t == 0) = true := by
  intro c h1 h2
  interval_cases c
  · exact sc_35_93_576
  · exact sc_35_93_577
  · exact sc_35_93_578
  · exact sc_35_93_579
  · exact sc_35_93_580
  · exact sc_35_93_581
  · exact sc_35_93_582
  · exact sc_35_93_583
  · exact sc_35_93_584
  · exact sc_35_93_585
  · exact sc_35_93_586
  · exact sc_35_93_587
  · exact sc_35_93_588
  · exact sc_35_93_589
  · exact sc_35_93_590
  · exact sc_35_93_591
  · exact sc_35_93_592
  · exact sc_35_93_593
  · exact sc_35_93_594
  · exact sc_35_93_595
  · exact sc_35_93_596
  · exact sc_35_93_597
  · exact sc_35_93_598
  · exact sc_35_93_599
  · exact sc_35_93_600
  · exact sc_35_93_601
  · exact sc_35_93_602
  · exact sc_35_93_603
  · exact sc_35_93_604
  · exact sc_35_93_605
  · exact sc_35_93_606
  · exact sc_35_93_607
  · exact sc_35_93_608
  · exact sc_35_93_609
  · exact sc_35_93_610
  · exact sc_35_93_611
  · exact sc_35_93_612
  · exact sc_35_93_613
  · exact sc_35_93_614
  · exact sc_35_93_615
  · exact sc_35_93_616
  · exact sc_35_93_617
  · exact sc_35_93_618
  · exact sc_35_93_619
  · exact sc_35_93_620
  · exact sc_35_93_621
  · exact sc_35_93_622
  · exact sc_35_93_623
  · exact sc_35_93_624
  · exact sc_35_93_625
  · exact sc_35_93_626
  · exact sc_35_93_627
  · exact sc_35_93_628
  · exact sc_35_93_629
  · exact sc_35_93_630
  · exact sc_35_93_631
  · exact sc_35_93_632
  · exact sc_35_93_633
  · exact sc_35_93_634
  · exact sc_35_93_635
  · exact sc_35_93_636
  · exact sc_35_93_637
  · exact sc_35_93_638
  · exact sc_35_93_639

end CFSG.LeanEval.Ore.Fi23S.Asm
