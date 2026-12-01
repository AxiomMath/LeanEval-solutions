module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_768
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_769
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_770
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_771
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_772
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_773
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_774
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_775
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_776
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_777
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_778
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_779
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_780
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_781
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_782
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_783
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_784
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_785
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_786
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_787
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_788
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_789
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_790
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_791
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_792
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_793
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_794
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_795
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_796
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_797
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_798
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_799
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_800
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_801
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_802
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_803
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_804
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_805
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_806
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_807
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_808
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_809
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_810
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_811
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_812
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_813
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_814
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_815
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_816
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_817
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_818
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_819
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_820
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_821
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_822
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_823
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_824
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_825
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_826
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_827
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_828
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_829
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_830
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_831

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

theorem blk_35_93_12 : ∀ c, 768 ≤ c → c < 832 →
    ((((cfgP ⟨35, by decide⟩ ⟨93, by decide⟩).Ts 0 []).drop (10 * c)).take 10).all
    (fun t => (cfgP ⟨35, by decide⟩ ⟨93, by decide⟩).subT 5 0 [] t == 0) = true := by
  intro c h1 h2
  interval_cases c
  · exact sc_35_93_768
  · exact sc_35_93_769
  · exact sc_35_93_770
  · exact sc_35_93_771
  · exact sc_35_93_772
  · exact sc_35_93_773
  · exact sc_35_93_774
  · exact sc_35_93_775
  · exact sc_35_93_776
  · exact sc_35_93_777
  · exact sc_35_93_778
  · exact sc_35_93_779
  · exact sc_35_93_780
  · exact sc_35_93_781
  · exact sc_35_93_782
  · exact sc_35_93_783
  · exact sc_35_93_784
  · exact sc_35_93_785
  · exact sc_35_93_786
  · exact sc_35_93_787
  · exact sc_35_93_788
  · exact sc_35_93_789
  · exact sc_35_93_790
  · exact sc_35_93_791
  · exact sc_35_93_792
  · exact sc_35_93_793
  · exact sc_35_93_794
  · exact sc_35_93_795
  · exact sc_35_93_796
  · exact sc_35_93_797
  · exact sc_35_93_798
  · exact sc_35_93_799
  · exact sc_35_93_800
  · exact sc_35_93_801
  · exact sc_35_93_802
  · exact sc_35_93_803
  · exact sc_35_93_804
  · exact sc_35_93_805
  · exact sc_35_93_806
  · exact sc_35_93_807
  · exact sc_35_93_808
  · exact sc_35_93_809
  · exact sc_35_93_810
  · exact sc_35_93_811
  · exact sc_35_93_812
  · exact sc_35_93_813
  · exact sc_35_93_814
  · exact sc_35_93_815
  · exact sc_35_93_816
  · exact sc_35_93_817
  · exact sc_35_93_818
  · exact sc_35_93_819
  · exact sc_35_93_820
  · exact sc_35_93_821
  · exact sc_35_93_822
  · exact sc_35_93_823
  · exact sc_35_93_824
  · exact sc_35_93_825
  · exact sc_35_93_826
  · exact sc_35_93_827
  · exact sc_35_93_828
  · exact sc_35_93_829
  · exact sc_35_93_830
  · exact sc_35_93_831

end CFSG.LeanEval.Ore.Fi23S.Asm
