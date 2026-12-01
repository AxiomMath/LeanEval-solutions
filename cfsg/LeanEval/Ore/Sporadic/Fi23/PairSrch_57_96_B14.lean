module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_896
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_897
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_898
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_899
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_900
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_901
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_902
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_903
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_904
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_905
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_906
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_907
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_908
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_909
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_910
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_911
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_912
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_913
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_914
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_915
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_916
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_917
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_918
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_919
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_920
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_921
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_922
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_923
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_924
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_925
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_926
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_927
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_928
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_929
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_930
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_931
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_932
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_933
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_934
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_935
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_936
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_937
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_938
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_939
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_940
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_941
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_942
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_943
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_944
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_945
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_946
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_947
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_948
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_949
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_950
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_951
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_952
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_953
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_954
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_955
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_956
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_957
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_958
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_959

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

theorem blk_57_96_14 : ∀ c, 896 ≤ c → c < 960 →
    ((((cfgP ⟨57, by decide⟩ ⟨96, by decide⟩).Ts 0 []).drop (10 * c)).take 10).all
    (fun t => (cfgP ⟨57, by decide⟩ ⟨96, by decide⟩).subT 5 0 [] t == 0) = true := by
  intro c h1 h2
  interval_cases c
  · exact sc_57_96_896
  · exact sc_57_96_897
  · exact sc_57_96_898
  · exact sc_57_96_899
  · exact sc_57_96_900
  · exact sc_57_96_901
  · exact sc_57_96_902
  · exact sc_57_96_903
  · exact sc_57_96_904
  · exact sc_57_96_905
  · exact sc_57_96_906
  · exact sc_57_96_907
  · exact sc_57_96_908
  · exact sc_57_96_909
  · exact sc_57_96_910
  · exact sc_57_96_911
  · exact sc_57_96_912
  · exact sc_57_96_913
  · exact sc_57_96_914
  · exact sc_57_96_915
  · exact sc_57_96_916
  · exact sc_57_96_917
  · exact sc_57_96_918
  · exact sc_57_96_919
  · exact sc_57_96_920
  · exact sc_57_96_921
  · exact sc_57_96_922
  · exact sc_57_96_923
  · exact sc_57_96_924
  · exact sc_57_96_925
  · exact sc_57_96_926
  · exact sc_57_96_927
  · exact sc_57_96_928
  · exact sc_57_96_929
  · exact sc_57_96_930
  · exact sc_57_96_931
  · exact sc_57_96_932
  · exact sc_57_96_933
  · exact sc_57_96_934
  · exact sc_57_96_935
  · exact sc_57_96_936
  · exact sc_57_96_937
  · exact sc_57_96_938
  · exact sc_57_96_939
  · exact sc_57_96_940
  · exact sc_57_96_941
  · exact sc_57_96_942
  · exact sc_57_96_943
  · exact sc_57_96_944
  · exact sc_57_96_945
  · exact sc_57_96_946
  · exact sc_57_96_947
  · exact sc_57_96_948
  · exact sc_57_96_949
  · exact sc_57_96_950
  · exact sc_57_96_951
  · exact sc_57_96_952
  · exact sc_57_96_953
  · exact sc_57_96_954
  · exact sc_57_96_955
  · exact sc_57_96_956
  · exact sc_57_96_957
  · exact sc_57_96_958
  · exact sc_57_96_959

end CFSG.LeanEval.Ore.Fi23S.Asm
