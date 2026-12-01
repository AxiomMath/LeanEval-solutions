module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36aH.Fc_0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36aH.Fc_1
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36aH.Fc_2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36aH.Fc_3
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36aH.Fc_4
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36aH.Fc_5
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36aH.Fc_6
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36aH.Fc_7
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36aH.Fc_8
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36aH.Fc_9
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36aH.Fc_10
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36aH.Fc_11
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36aH.Fc_12

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000

theorem C36aH_fchk_g0 : ∀ j, 0 ≤ j → j < 13 → (((C36aH_F).drop (j * 40)).take 40).all (fixChk C36aH_cs 18) = true := by
  intro j h1 h2
  interval_cases j
  · exact C36aH_fchk_c0
  · exact C36aH_fchk_c1
  · exact C36aH_fchk_c2
  · exact C36aH_fchk_c3
  · exact C36aH_fchk_c4
  · exact C36aH_fchk_c5
  · exact C36aH_fchk_c6
  · exact C36aH_fchk_c7
  · exact C36aH_fchk_c8
  · exact C36aH_fchk_c9
  · exact C36aH_fchk_c10
  · exact C36aH_fchk_c11
  · exact C36aH_fchk_c12

end CFSG.LeanEval.Ore.Fi24S
