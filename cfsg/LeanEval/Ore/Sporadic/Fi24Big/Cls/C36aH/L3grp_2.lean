module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36aH.L3_80
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36aH.L3_81
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36aH.L3_82
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36aH.L3_83
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36aH.L3_84
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36aH.L3_85
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36aH.L3_86
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36aH.L3_87
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36aH.L3_88
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36aH.L3_89
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36aH.L3_90
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36aH.L3_91
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36aH.L3_92
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36aH.L3_93
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36aH.L3_94
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36aH.L3_95
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36aH.L3_96
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36aH.L3_97
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36aH.L3_98
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36aH.L3_99
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36aH.L3_100

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000

theorem C36aH_lv3_g2 : ∀ j, 80 ≤ j → j < 101 → (((C36aH_cfg.Ts 3 C36aH_cfg.E.idC).drop (j * 933)).take 933).all (okT C36aH_cfg (C36aH_A 3) 3) = true := by
  intro j h1 h2
  interval_cases j
  · exact C36aH_lv3_c80
  · exact C36aH_lv3_c81
  · exact C36aH_lv3_c82
  · exact C36aH_lv3_c83
  · exact C36aH_lv3_c84
  · exact C36aH_lv3_c85
  · exact C36aH_lv3_c86
  · exact C36aH_lv3_c87
  · exact C36aH_lv3_c88
  · exact C36aH_lv3_c89
  · exact C36aH_lv3_c90
  · exact C36aH_lv3_c91
  · exact C36aH_lv3_c92
  · exact C36aH_lv3_c93
  · exact C36aH_lv3_c94
  · exact C36aH_lv3_c95
  · exact C36aH_lv3_c96
  · exact C36aH_lv3_c97
  · exact C36aH_lv3_c98
  · exact C36aH_lv3_c99
  · exact C36aH_lv3_c100

end CFSG.LeanEval.Ore.Fi24S
