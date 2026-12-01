module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_768
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_769
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_770
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_771
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_772
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_773
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_774
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_775
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_776
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_777
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_778
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_779
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_780
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_781
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_782
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_783
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_784
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_785
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_786
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_787
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_788
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_789
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_790
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_791
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_792
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_793
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_794
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_795
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_796
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_797
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_798
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_799
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_800
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_801
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_802
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_803
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_804
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_805
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_806
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_807
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_808
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_809
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_810
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_811
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_812
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_813
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_814
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_815
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_816
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_817
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_818
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_819
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_820
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_821
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_822
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_823
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_824
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_825
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_826
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_827
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_828
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_829
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_830
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_831

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

theorem blk_57_96_12 : ∀ c, 768 ≤ c → c < 832 →
    ((((cfgP ⟨57, by decide⟩ ⟨96, by decide⟩).Ts 0 []).drop (10 * c)).take 10).all
    (fun t => (cfgP ⟨57, by decide⟩ ⟨96, by decide⟩).subT 5 0 [] t == 0) = true := by
  intro c h1 h2
  interval_cases c
  · exact sc_57_96_768
  · exact sc_57_96_769
  · exact sc_57_96_770
  · exact sc_57_96_771
  · exact sc_57_96_772
  · exact sc_57_96_773
  · exact sc_57_96_774
  · exact sc_57_96_775
  · exact sc_57_96_776
  · exact sc_57_96_777
  · exact sc_57_96_778
  · exact sc_57_96_779
  · exact sc_57_96_780
  · exact sc_57_96_781
  · exact sc_57_96_782
  · exact sc_57_96_783
  · exact sc_57_96_784
  · exact sc_57_96_785
  · exact sc_57_96_786
  · exact sc_57_96_787
  · exact sc_57_96_788
  · exact sc_57_96_789
  · exact sc_57_96_790
  · exact sc_57_96_791
  · exact sc_57_96_792
  · exact sc_57_96_793
  · exact sc_57_96_794
  · exact sc_57_96_795
  · exact sc_57_96_796
  · exact sc_57_96_797
  · exact sc_57_96_798
  · exact sc_57_96_799
  · exact sc_57_96_800
  · exact sc_57_96_801
  · exact sc_57_96_802
  · exact sc_57_96_803
  · exact sc_57_96_804
  · exact sc_57_96_805
  · exact sc_57_96_806
  · exact sc_57_96_807
  · exact sc_57_96_808
  · exact sc_57_96_809
  · exact sc_57_96_810
  · exact sc_57_96_811
  · exact sc_57_96_812
  · exact sc_57_96_813
  · exact sc_57_96_814
  · exact sc_57_96_815
  · exact sc_57_96_816
  · exact sc_57_96_817
  · exact sc_57_96_818
  · exact sc_57_96_819
  · exact sc_57_96_820
  · exact sc_57_96_821
  · exact sc_57_96_822
  · exact sc_57_96_823
  · exact sc_57_96_824
  · exact sc_57_96_825
  · exact sc_57_96_826
  · exact sc_57_96_827
  · exact sc_57_96_828
  · exact sc_57_96_829
  · exact sc_57_96_830
  · exact sc_57_96_831

end CFSG.LeanEval.Ore.Fi23S.Asm
