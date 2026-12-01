module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_896
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_897
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_898
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_899
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_900
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_901
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_902
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_903
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_904
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_905
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_906
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_907
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_908
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_909
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_910
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_911
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_912
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_913
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_914
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_915
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_916
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_917
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_918
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_919
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_920
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_921
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_922
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_923
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_924
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_925
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_926
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_927
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_928
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_929
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_930
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_931
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_932
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_933
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_934
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_935
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_936
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_937
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_938
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_939
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_940
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_941
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_942
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_943
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_944
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_945
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_946
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_947
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_948
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_949
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_950
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_951
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_952
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_953
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_954
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_955
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_956
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_957
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_958
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_959

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

theorem blk_35_93_14 : ∀ c, 896 ≤ c → c < 960 →
    ((((cfgP ⟨35, by decide⟩ ⟨93, by decide⟩).Ts 0 []).drop (10 * c)).take 10).all
    (fun t => (cfgP ⟨35, by decide⟩ ⟨93, by decide⟩).subT 5 0 [] t == 0) = true := by
  intro c h1 h2
  interval_cases c
  · exact sc_35_93_896
  · exact sc_35_93_897
  · exact sc_35_93_898
  · exact sc_35_93_899
  · exact sc_35_93_900
  · exact sc_35_93_901
  · exact sc_35_93_902
  · exact sc_35_93_903
  · exact sc_35_93_904
  · exact sc_35_93_905
  · exact sc_35_93_906
  · exact sc_35_93_907
  · exact sc_35_93_908
  · exact sc_35_93_909
  · exact sc_35_93_910
  · exact sc_35_93_911
  · exact sc_35_93_912
  · exact sc_35_93_913
  · exact sc_35_93_914
  · exact sc_35_93_915
  · exact sc_35_93_916
  · exact sc_35_93_917
  · exact sc_35_93_918
  · exact sc_35_93_919
  · exact sc_35_93_920
  · exact sc_35_93_921
  · exact sc_35_93_922
  · exact sc_35_93_923
  · exact sc_35_93_924
  · exact sc_35_93_925
  · exact sc_35_93_926
  · exact sc_35_93_927
  · exact sc_35_93_928
  · exact sc_35_93_929
  · exact sc_35_93_930
  · exact sc_35_93_931
  · exact sc_35_93_932
  · exact sc_35_93_933
  · exact sc_35_93_934
  · exact sc_35_93_935
  · exact sc_35_93_936
  · exact sc_35_93_937
  · exact sc_35_93_938
  · exact sc_35_93_939
  · exact sc_35_93_940
  · exact sc_35_93_941
  · exact sc_35_93_942
  · exact sc_35_93_943
  · exact sc_35_93_944
  · exact sc_35_93_945
  · exact sc_35_93_946
  · exact sc_35_93_947
  · exact sc_35_93_948
  · exact sc_35_93_949
  · exact sc_35_93_950
  · exact sc_35_93_951
  · exact sc_35_93_952
  · exact sc_35_93_953
  · exact sc_35_93_954
  · exact sc_35_93_955
  · exact sc_35_93_956
  · exact sc_35_93_957
  · exact sc_35_93_958
  · exact sc_35_93_959

end CFSG.LeanEval.Ore.Fi23S.Asm
