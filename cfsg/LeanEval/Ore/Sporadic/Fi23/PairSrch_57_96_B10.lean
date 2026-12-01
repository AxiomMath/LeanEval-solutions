module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_640
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_641
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_642
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_643
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_644
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_645
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_646
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_647
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_648
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_649
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_650
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_651
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_652
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_653
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_654
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_655
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_656
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_657
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_658
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_659
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_660
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_661
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_662
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_663
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_664
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_665
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_666
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_667
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_668
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_669
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_670
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_671
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_672
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_673
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_674
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_675
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_676
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_677
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_678
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_679
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_680
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_681
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_682
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_683
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_684
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_685
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_686
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_687
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_688
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_689
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_690
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_691
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_692
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_693
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_694
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_695
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_696
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_697
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_698
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_699
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_700
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_701
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_702
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_703

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

theorem blk_57_96_10 : ∀ c, 640 ≤ c → c < 704 →
    ((((cfgP ⟨57, by decide⟩ ⟨96, by decide⟩).Ts 0 []).drop (10 * c)).take 10).all
    (fun t => (cfgP ⟨57, by decide⟩ ⟨96, by decide⟩).subT 5 0 [] t == 0) = true := by
  intro c h1 h2
  interval_cases c
  · exact sc_57_96_640
  · exact sc_57_96_641
  · exact sc_57_96_642
  · exact sc_57_96_643
  · exact sc_57_96_644
  · exact sc_57_96_645
  · exact sc_57_96_646
  · exact sc_57_96_647
  · exact sc_57_96_648
  · exact sc_57_96_649
  · exact sc_57_96_650
  · exact sc_57_96_651
  · exact sc_57_96_652
  · exact sc_57_96_653
  · exact sc_57_96_654
  · exact sc_57_96_655
  · exact sc_57_96_656
  · exact sc_57_96_657
  · exact sc_57_96_658
  · exact sc_57_96_659
  · exact sc_57_96_660
  · exact sc_57_96_661
  · exact sc_57_96_662
  · exact sc_57_96_663
  · exact sc_57_96_664
  · exact sc_57_96_665
  · exact sc_57_96_666
  · exact sc_57_96_667
  · exact sc_57_96_668
  · exact sc_57_96_669
  · exact sc_57_96_670
  · exact sc_57_96_671
  · exact sc_57_96_672
  · exact sc_57_96_673
  · exact sc_57_96_674
  · exact sc_57_96_675
  · exact sc_57_96_676
  · exact sc_57_96_677
  · exact sc_57_96_678
  · exact sc_57_96_679
  · exact sc_57_96_680
  · exact sc_57_96_681
  · exact sc_57_96_682
  · exact sc_57_96_683
  · exact sc_57_96_684
  · exact sc_57_96_685
  · exact sc_57_96_686
  · exact sc_57_96_687
  · exact sc_57_96_688
  · exact sc_57_96_689
  · exact sc_57_96_690
  · exact sc_57_96_691
  · exact sc_57_96_692
  · exact sc_57_96_693
  · exact sc_57_96_694
  · exact sc_57_96_695
  · exact sc_57_96_696
  · exact sc_57_96_697
  · exact sc_57_96_698
  · exact sc_57_96_699
  · exact sc_57_96_700
  · exact sc_57_96_701
  · exact sc_57_96_702
  · exact sc_57_96_703

end CFSG.LeanEval.Ore.Fi23S.Asm
