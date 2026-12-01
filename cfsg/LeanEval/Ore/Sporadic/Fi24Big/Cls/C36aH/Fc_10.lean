module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36aH.Defs
public import LeanEval.Ore.Sporadic.Fi24Big.ClsFinal

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000

theorem C36aH_fchk_c10 : (((C36aH_F).drop 400).take 40).all (fixChk C36aH_cs 18) = true := by decide +kernel

end CFSG.LeanEval.Ore.Fi24S
