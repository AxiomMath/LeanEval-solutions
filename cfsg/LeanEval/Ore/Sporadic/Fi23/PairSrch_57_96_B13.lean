module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_832
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_833
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_834
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_835
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_836
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_837
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_838
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_839
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_840
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_841
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_842
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_843
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_844
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_845
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_846
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_847
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_848
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_849
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_850
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_851
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_852
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_853
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_854
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_855
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_856
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_857
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_858
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_859
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_860
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_861
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_862
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_863
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_864
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_865
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_866
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_867
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_868
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_869
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_870
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_871
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_872
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_873
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_874
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_875
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_876
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_877
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_878
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_879
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_880
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_881
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_882
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_883
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_884
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_885
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_886
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_887
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_888
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_889
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_890
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_891
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_892
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_893
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_894
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_895

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

theorem blk_57_96_13 : ∀ c, 832 ≤ c → c < 896 →
    ((((cfgP ⟨57, by decide⟩ ⟨96, by decide⟩).Ts 0 []).drop (10 * c)).take 10).all
    (fun t => (cfgP ⟨57, by decide⟩ ⟨96, by decide⟩).subT 5 0 [] t == 0) = true := by
  intro c h1 h2
  interval_cases c
  · exact sc_57_96_832
  · exact sc_57_96_833
  · exact sc_57_96_834
  · exact sc_57_96_835
  · exact sc_57_96_836
  · exact sc_57_96_837
  · exact sc_57_96_838
  · exact sc_57_96_839
  · exact sc_57_96_840
  · exact sc_57_96_841
  · exact sc_57_96_842
  · exact sc_57_96_843
  · exact sc_57_96_844
  · exact sc_57_96_845
  · exact sc_57_96_846
  · exact sc_57_96_847
  · exact sc_57_96_848
  · exact sc_57_96_849
  · exact sc_57_96_850
  · exact sc_57_96_851
  · exact sc_57_96_852
  · exact sc_57_96_853
  · exact sc_57_96_854
  · exact sc_57_96_855
  · exact sc_57_96_856
  · exact sc_57_96_857
  · exact sc_57_96_858
  · exact sc_57_96_859
  · exact sc_57_96_860
  · exact sc_57_96_861
  · exact sc_57_96_862
  · exact sc_57_96_863
  · exact sc_57_96_864
  · exact sc_57_96_865
  · exact sc_57_96_866
  · exact sc_57_96_867
  · exact sc_57_96_868
  · exact sc_57_96_869
  · exact sc_57_96_870
  · exact sc_57_96_871
  · exact sc_57_96_872
  · exact sc_57_96_873
  · exact sc_57_96_874
  · exact sc_57_96_875
  · exact sc_57_96_876
  · exact sc_57_96_877
  · exact sc_57_96_878
  · exact sc_57_96_879
  · exact sc_57_96_880
  · exact sc_57_96_881
  · exact sc_57_96_882
  · exact sc_57_96_883
  · exact sc_57_96_884
  · exact sc_57_96_885
  · exact sc_57_96_886
  · exact sc_57_96_887
  · exact sc_57_96_888
  · exact sc_57_96_889
  · exact sc_57_96_890
  · exact sc_57_96_891
  · exact sc_57_96_892
  · exact sc_57_96_893
  · exact sc_57_96_894
  · exact sc_57_96_895

end CFSG.LeanEval.Ore.Fi23S.Asm
