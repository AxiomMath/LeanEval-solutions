module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_832
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_833
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_834
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_835
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_836
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_837
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_838
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_839
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_840
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_841
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_842
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_843
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_844
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_845
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_846
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_847
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_848
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_849
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_850
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_851
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_852
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_853
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_854
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_855
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_856
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_857
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_858
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_859
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_860
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_861
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_862
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_863
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_864
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_865
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_866
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_867
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_868
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_869
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_870
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_871
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_872
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_873
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_874
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_875
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_876
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_877
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_878
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_879
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_880
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_881
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_882
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_883
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_884
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_885
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_886
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_887
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_888
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_889
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_890
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_891
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_892
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_893
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_894
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_895

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

theorem blk_35_93_13 : ∀ c, 832 ≤ c → c < 896 →
    ((((cfgP ⟨35, by decide⟩ ⟨93, by decide⟩).Ts 0 []).drop (10 * c)).take 10).all
    (fun t => (cfgP ⟨35, by decide⟩ ⟨93, by decide⟩).subT 5 0 [] t == 0) = true := by
  intro c h1 h2
  interval_cases c
  · exact sc_35_93_832
  · exact sc_35_93_833
  · exact sc_35_93_834
  · exact sc_35_93_835
  · exact sc_35_93_836
  · exact sc_35_93_837
  · exact sc_35_93_838
  · exact sc_35_93_839
  · exact sc_35_93_840
  · exact sc_35_93_841
  · exact sc_35_93_842
  · exact sc_35_93_843
  · exact sc_35_93_844
  · exact sc_35_93_845
  · exact sc_35_93_846
  · exact sc_35_93_847
  · exact sc_35_93_848
  · exact sc_35_93_849
  · exact sc_35_93_850
  · exact sc_35_93_851
  · exact sc_35_93_852
  · exact sc_35_93_853
  · exact sc_35_93_854
  · exact sc_35_93_855
  · exact sc_35_93_856
  · exact sc_35_93_857
  · exact sc_35_93_858
  · exact sc_35_93_859
  · exact sc_35_93_860
  · exact sc_35_93_861
  · exact sc_35_93_862
  · exact sc_35_93_863
  · exact sc_35_93_864
  · exact sc_35_93_865
  · exact sc_35_93_866
  · exact sc_35_93_867
  · exact sc_35_93_868
  · exact sc_35_93_869
  · exact sc_35_93_870
  · exact sc_35_93_871
  · exact sc_35_93_872
  · exact sc_35_93_873
  · exact sc_35_93_874
  · exact sc_35_93_875
  · exact sc_35_93_876
  · exact sc_35_93_877
  · exact sc_35_93_878
  · exact sc_35_93_879
  · exact sc_35_93_880
  · exact sc_35_93_881
  · exact sc_35_93_882
  · exact sc_35_93_883
  · exact sc_35_93_884
  · exact sc_35_93_885
  · exact sc_35_93_886
  · exact sc_35_93_887
  · exact sc_35_93_888
  · exact sc_35_93_889
  · exact sc_35_93_890
  · exact sc_35_93_891
  · exact sc_35_93_892
  · exact sc_35_93_893
  · exact sc_35_93_894
  · exact sc_35_93_895

end CFSG.LeanEval.Ore.Fi23S.Asm
