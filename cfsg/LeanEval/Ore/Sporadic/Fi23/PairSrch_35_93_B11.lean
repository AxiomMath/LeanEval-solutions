module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_704
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_705
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_706
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_707
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_708
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_709
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_710
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_711
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_712
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_713
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_714
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_715
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_716
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_717
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_718
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_719
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_720
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_721
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_722
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_723
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_724
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_725
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_726
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_727
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_728
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_729
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_730
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_731
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_732
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_733
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_734
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_735
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_736
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_737
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_738
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_739
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_740
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_741
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_742
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_743
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_744
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_745
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_746
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_747
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_748
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_749
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_750
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_751
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_752
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_753
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_754
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_755
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_756
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_757
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_758
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_759
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_760
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_761
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_762
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_763
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_764
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_765
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_766
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_767

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

theorem blk_35_93_11 : ∀ c, 704 ≤ c → c < 768 →
    ((((cfgP ⟨35, by decide⟩ ⟨93, by decide⟩).Ts 0 []).drop (10 * c)).take 10).all
    (fun t => (cfgP ⟨35, by decide⟩ ⟨93, by decide⟩).subT 5 0 [] t == 0) = true := by
  intro c h1 h2
  interval_cases c
  · exact sc_35_93_704
  · exact sc_35_93_705
  · exact sc_35_93_706
  · exact sc_35_93_707
  · exact sc_35_93_708
  · exact sc_35_93_709
  · exact sc_35_93_710
  · exact sc_35_93_711
  · exact sc_35_93_712
  · exact sc_35_93_713
  · exact sc_35_93_714
  · exact sc_35_93_715
  · exact sc_35_93_716
  · exact sc_35_93_717
  · exact sc_35_93_718
  · exact sc_35_93_719
  · exact sc_35_93_720
  · exact sc_35_93_721
  · exact sc_35_93_722
  · exact sc_35_93_723
  · exact sc_35_93_724
  · exact sc_35_93_725
  · exact sc_35_93_726
  · exact sc_35_93_727
  · exact sc_35_93_728
  · exact sc_35_93_729
  · exact sc_35_93_730
  · exact sc_35_93_731
  · exact sc_35_93_732
  · exact sc_35_93_733
  · exact sc_35_93_734
  · exact sc_35_93_735
  · exact sc_35_93_736
  · exact sc_35_93_737
  · exact sc_35_93_738
  · exact sc_35_93_739
  · exact sc_35_93_740
  · exact sc_35_93_741
  · exact sc_35_93_742
  · exact sc_35_93_743
  · exact sc_35_93_744
  · exact sc_35_93_745
  · exact sc_35_93_746
  · exact sc_35_93_747
  · exact sc_35_93_748
  · exact sc_35_93_749
  · exact sc_35_93_750
  · exact sc_35_93_751
  · exact sc_35_93_752
  · exact sc_35_93_753
  · exact sc_35_93_754
  · exact sc_35_93_755
  · exact sc_35_93_756
  · exact sc_35_93_757
  · exact sc_35_93_758
  · exact sc_35_93_759
  · exact sc_35_93_760
  · exact sc_35_93_761
  · exact sc_35_93_762
  · exact sc_35_93_763
  · exact sc_35_93_764
  · exact sc_35_93_765
  · exact sc_35_93_766
  · exact sc_35_93_767

end CFSG.LeanEval.Ore.Fi23S.Asm
