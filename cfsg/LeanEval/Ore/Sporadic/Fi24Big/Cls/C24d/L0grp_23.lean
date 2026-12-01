module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_920
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_921
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_922
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_923
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_924
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_925
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_926
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_927
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_928
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_929
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_930
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_931
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_932
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_933
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_934
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_935
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_936
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_937
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_938
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_939
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_940
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_941
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_942
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_943
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_944
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_945
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_946
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_947
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_948
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_949
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_950
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_951
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_952
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_953
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_954
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_955
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_956
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_957
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_958
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_959

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C24d_lv0_g23 : ∀ j, 920 ≤ j → j < 960 → (((C24d_cfg.Ts 0 C24d_cfg.E.idC).drop (j * 154)).take 154).all (okT C24d_cfg (C24d_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C24d_lv0_c920
  · exact C24d_lv0_c921
  · exact C24d_lv0_c922
  · exact C24d_lv0_c923
  · exact C24d_lv0_c924
  · exact C24d_lv0_c925
  · exact C24d_lv0_c926
  · exact C24d_lv0_c927
  · exact C24d_lv0_c928
  · exact C24d_lv0_c929
  · exact C24d_lv0_c930
  · exact C24d_lv0_c931
  · exact C24d_lv0_c932
  · exact C24d_lv0_c933
  · exact C24d_lv0_c934
  · exact C24d_lv0_c935
  · exact C24d_lv0_c936
  · exact C24d_lv0_c937
  · exact C24d_lv0_c938
  · exact C24d_lv0_c939
  · exact C24d_lv0_c940
  · exact C24d_lv0_c941
  · exact C24d_lv0_c942
  · exact C24d_lv0_c943
  · exact C24d_lv0_c944
  · exact C24d_lv0_c945
  · exact C24d_lv0_c946
  · exact C24d_lv0_c947
  · exact C24d_lv0_c948
  · exact C24d_lv0_c949
  · exact C24d_lv0_c950
  · exact C24d_lv0_c951
  · exact C24d_lv0_c952
  · exact C24d_lv0_c953
  · exact C24d_lv0_c954
  · exact C24d_lv0_c955
  · exact C24d_lv0_c956
  · exact C24d_lv0_c957
  · exact C24d_lv0_c958
  · exact C24d_lv0_c959

end CFSG.LeanEval.Ore.Fi24S
