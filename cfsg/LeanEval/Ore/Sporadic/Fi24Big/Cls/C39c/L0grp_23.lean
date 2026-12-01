module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_920
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_921
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_922
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_923
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_924
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_925
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_926
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_927
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_928
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_929
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_930
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_931
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_932
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_933
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_934
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_935
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_936
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_937
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_938
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_939
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_940
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_941
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_942
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_943
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_944
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_945
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_946
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_947
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_948
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_949
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_950
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_951
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_952
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_953
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_954
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_955
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_956
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_957
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_958
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_959

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C39c_lv0_g23 : ∀ j, 920 ≤ j → j < 960 → (((C39c_cfg.Ts 0 C39c_cfg.E.idC).drop (j * 311)).take 311).all (okT C39c_cfg (C39c_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C39c_lv0_c920
  · exact C39c_lv0_c921
  · exact C39c_lv0_c922
  · exact C39c_lv0_c923
  · exact C39c_lv0_c924
  · exact C39c_lv0_c925
  · exact C39c_lv0_c926
  · exact C39c_lv0_c927
  · exact C39c_lv0_c928
  · exact C39c_lv0_c929
  · exact C39c_lv0_c930
  · exact C39c_lv0_c931
  · exact C39c_lv0_c932
  · exact C39c_lv0_c933
  · exact C39c_lv0_c934
  · exact C39c_lv0_c935
  · exact C39c_lv0_c936
  · exact C39c_lv0_c937
  · exact C39c_lv0_c938
  · exact C39c_lv0_c939
  · exact C39c_lv0_c940
  · exact C39c_lv0_c941
  · exact C39c_lv0_c942
  · exact C39c_lv0_c943
  · exact C39c_lv0_c944
  · exact C39c_lv0_c945
  · exact C39c_lv0_c946
  · exact C39c_lv0_c947
  · exact C39c_lv0_c948
  · exact C39c_lv0_c949
  · exact C39c_lv0_c950
  · exact C39c_lv0_c951
  · exact C39c_lv0_c952
  · exact C39c_lv0_c953
  · exact C39c_lv0_c954
  · exact C39c_lv0_c955
  · exact C39c_lv0_c956
  · exact C39c_lv0_c957
  · exact C39c_lv0_c958
  · exact C39c_lv0_c959

end CFSG.LeanEval.Ore.Fi24S
