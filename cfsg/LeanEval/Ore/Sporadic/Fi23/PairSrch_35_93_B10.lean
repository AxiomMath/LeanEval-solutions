module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_640
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_641
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_642
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_643
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_644
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_645
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_646
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_647
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_648
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_649
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_650
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_651
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_652
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_653
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_654
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_655
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_656
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_657
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_658
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_659
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_660
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_661
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_662
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_663
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_664
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_665
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_666
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_667
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_668
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_669
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_670
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_671
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_672
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_673
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_674
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_675
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_676
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_677
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_678
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_679
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_680
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_681
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_682
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_683
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_684
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_685
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_686
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_687
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_688
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_689
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_690
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_691
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_692
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_693
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_694
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_695
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_696
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_697
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_698
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_699
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_700
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_701
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_702
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_703

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

theorem blk_35_93_10 : ∀ c, 640 ≤ c → c < 704 →
    ((((cfgP ⟨35, by decide⟩ ⟨93, by decide⟩).Ts 0 []).drop (10 * c)).take 10).all
    (fun t => (cfgP ⟨35, by decide⟩ ⟨93, by decide⟩).subT 5 0 [] t == 0) = true := by
  intro c h1 h2
  interval_cases c
  · exact sc_35_93_640
  · exact sc_35_93_641
  · exact sc_35_93_642
  · exact sc_35_93_643
  · exact sc_35_93_644
  · exact sc_35_93_645
  · exact sc_35_93_646
  · exact sc_35_93_647
  · exact sc_35_93_648
  · exact sc_35_93_649
  · exact sc_35_93_650
  · exact sc_35_93_651
  · exact sc_35_93_652
  · exact sc_35_93_653
  · exact sc_35_93_654
  · exact sc_35_93_655
  · exact sc_35_93_656
  · exact sc_35_93_657
  · exact sc_35_93_658
  · exact sc_35_93_659
  · exact sc_35_93_660
  · exact sc_35_93_661
  · exact sc_35_93_662
  · exact sc_35_93_663
  · exact sc_35_93_664
  · exact sc_35_93_665
  · exact sc_35_93_666
  · exact sc_35_93_667
  · exact sc_35_93_668
  · exact sc_35_93_669
  · exact sc_35_93_670
  · exact sc_35_93_671
  · exact sc_35_93_672
  · exact sc_35_93_673
  · exact sc_35_93_674
  · exact sc_35_93_675
  · exact sc_35_93_676
  · exact sc_35_93_677
  · exact sc_35_93_678
  · exact sc_35_93_679
  · exact sc_35_93_680
  · exact sc_35_93_681
  · exact sc_35_93_682
  · exact sc_35_93_683
  · exact sc_35_93_684
  · exact sc_35_93_685
  · exact sc_35_93_686
  · exact sc_35_93_687
  · exact sc_35_93_688
  · exact sc_35_93_689
  · exact sc_35_93_690
  · exact sc_35_93_691
  · exact sc_35_93_692
  · exact sc_35_93_693
  · exact sc_35_93_694
  · exact sc_35_93_695
  · exact sc_35_93_696
  · exact sc_35_93_697
  · exact sc_35_93_698
  · exact sc_35_93_699
  · exact sc_35_93_700
  · exact sc_35_93_701
  · exact sc_35_93_702
  · exact sc_35_93_703

end CFSG.LeanEval.Ore.Fi23S.Asm
