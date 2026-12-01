module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_704
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_705
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_706
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_707
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_708
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_709
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_710
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_711
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_712
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_713
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_714
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_715
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_716
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_717
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_718
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_719
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_720
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_721
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_722
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_723
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_724
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_725
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_726
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_727
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_728
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_729
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_730
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_731
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_732
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_733
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_734
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_735
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_736
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_737
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_738
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_739
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_740
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_741
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_742
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_743
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_744
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_745
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_746
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_747
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_748
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_749
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_750
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_751
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_752
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_753
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_754
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_755
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_756
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_757
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_758
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_759
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_760
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_761
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_762
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_763
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_764
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_765
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_766
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_767

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

theorem blk_57_96_11 : ∀ c, 704 ≤ c → c < 768 →
    ((((cfgP ⟨57, by decide⟩ ⟨96, by decide⟩).Ts 0 []).drop (10 * c)).take 10).all
    (fun t => (cfgP ⟨57, by decide⟩ ⟨96, by decide⟩).subT 5 0 [] t == 0) = true := by
  intro c h1 h2
  interval_cases c
  · exact sc_57_96_704
  · exact sc_57_96_705
  · exact sc_57_96_706
  · exact sc_57_96_707
  · exact sc_57_96_708
  · exact sc_57_96_709
  · exact sc_57_96_710
  · exact sc_57_96_711
  · exact sc_57_96_712
  · exact sc_57_96_713
  · exact sc_57_96_714
  · exact sc_57_96_715
  · exact sc_57_96_716
  · exact sc_57_96_717
  · exact sc_57_96_718
  · exact sc_57_96_719
  · exact sc_57_96_720
  · exact sc_57_96_721
  · exact sc_57_96_722
  · exact sc_57_96_723
  · exact sc_57_96_724
  · exact sc_57_96_725
  · exact sc_57_96_726
  · exact sc_57_96_727
  · exact sc_57_96_728
  · exact sc_57_96_729
  · exact sc_57_96_730
  · exact sc_57_96_731
  · exact sc_57_96_732
  · exact sc_57_96_733
  · exact sc_57_96_734
  · exact sc_57_96_735
  · exact sc_57_96_736
  · exact sc_57_96_737
  · exact sc_57_96_738
  · exact sc_57_96_739
  · exact sc_57_96_740
  · exact sc_57_96_741
  · exact sc_57_96_742
  · exact sc_57_96_743
  · exact sc_57_96_744
  · exact sc_57_96_745
  · exact sc_57_96_746
  · exact sc_57_96_747
  · exact sc_57_96_748
  · exact sc_57_96_749
  · exact sc_57_96_750
  · exact sc_57_96_751
  · exact sc_57_96_752
  · exact sc_57_96_753
  · exact sc_57_96_754
  · exact sc_57_96_755
  · exact sc_57_96_756
  · exact sc_57_96_757
  · exact sc_57_96_758
  · exact sc_57_96_759
  · exact sc_57_96_760
  · exact sc_57_96_761
  · exact sc_57_96_762
  · exact sc_57_96_763
  · exact sc_57_96_764
  · exact sc_57_96_765
  · exact sc_57_96_766
  · exact sc_57_96_767

end CFSG.LeanEval.Ore.Fi23S.Asm
