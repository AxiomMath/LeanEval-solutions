module

public import LeanEval.Ore.Sporadic.Fi24Big.ClsFinal
public import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option Elab.async false
set_option maxRecDepth 100000

theorem C9dR_fixok : CFSG.KC.Fi24FixP.fixOK (CFSG.KC.Fi24NetPt.planeL CFSG.KD.Fi24Net.NW) (List.flatten (List.replicate 3 [4, 14, 8, 15, 5, 14, 16, 1, 4, 14, 8, 15, 5, 14, 16, 1, 4, 14, 8, 15, 5, 14, 16, 1])) 1485 = true := by quickRfl

end CFSG.LeanEval.Ore.Fi24S
