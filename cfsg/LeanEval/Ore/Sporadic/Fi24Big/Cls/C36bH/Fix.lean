module

public import LeanEval.Ore.Sporadic.Fi24Big.ClsFinal
public import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option Elab.async false
set_option maxRecDepth 100000

theorem C36bH_fixok : CFSG.KC.Fi24FixP.fixOK (CFSG.KC.Fi24NetPt.planeL CFSG.KD.Fi24Net.NW) (List.flatten (List.replicate 18 [2, 18, 17, 22, 12, 18, 8, 24, 0])) 504 = true := by quickRfl

end CFSG.LeanEval.Ore.Fi24S
