module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_1000
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_1001
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_1002
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_1003
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_1004
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_1005
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_1006
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_1007
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_1008
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_1009
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_1010
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_1011
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_1012
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_1013
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_1014
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_1015
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_1016
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_1017
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_1018
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_1019
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_1020
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_1021
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_1022
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_1023
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_1024
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_1025
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_1026
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_1027
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_1028
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_1029
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_1030
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_1031
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_1032
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_1033
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_1034
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_1035
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_1036
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_1037
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_1038
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_1039

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C6k_lv0_g25 : ∀ j, 1000 ≤ j → j < 1040 → (((C6k_cfg.Ts 0 C6k_cfg.E.idC).drop (j * 226)).take 226).all (okT C6k_cfg (C6k_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C6k_lv0_c1000
  · exact C6k_lv0_c1001
  · exact C6k_lv0_c1002
  · exact C6k_lv0_c1003
  · exact C6k_lv0_c1004
  · exact C6k_lv0_c1005
  · exact C6k_lv0_c1006
  · exact C6k_lv0_c1007
  · exact C6k_lv0_c1008
  · exact C6k_lv0_c1009
  · exact C6k_lv0_c1010
  · exact C6k_lv0_c1011
  · exact C6k_lv0_c1012
  · exact C6k_lv0_c1013
  · exact C6k_lv0_c1014
  · exact C6k_lv0_c1015
  · exact C6k_lv0_c1016
  · exact C6k_lv0_c1017
  · exact C6k_lv0_c1018
  · exact C6k_lv0_c1019
  · exact C6k_lv0_c1020
  · exact C6k_lv0_c1021
  · exact C6k_lv0_c1022
  · exact C6k_lv0_c1023
  · exact C6k_lv0_c1024
  · exact C6k_lv0_c1025
  · exact C6k_lv0_c1026
  · exact C6k_lv0_c1027
  · exact C6k_lv0_c1028
  · exact C6k_lv0_c1029
  · exact C6k_lv0_c1030
  · exact C6k_lv0_c1031
  · exact C6k_lv0_c1032
  · exact C6k_lv0_c1033
  · exact C6k_lv0_c1034
  · exact C6k_lv0_c1035
  · exact C6k_lv0_c1036
  · exact C6k_lv0_c1037
  · exact C6k_lv0_c1038
  · exact C6k_lv0_c1039

end CFSG.LeanEval.Ore.Fi24S
