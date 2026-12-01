module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.Defs
public import LeanEval.Ore.Sporadic.Fi24Big.ClsFinal
public import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option Elab.async false
set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem P80_81b_fixok2 : CFSG.KC.Fi24FixP.fixOK (CFSG.KC.Fi24NetPt.planeL CFSG.KD.Fi24Net.NW)
    (List.flatten (List.replicate (5 * 2) P80_81b_rw1)) 2 = true := by quickRfl
theorem P80_81b_fixok8 : CFSG.KC.Fi24FixP.fixOK (CFSG.KC.Fi24NetPt.planeL CFSG.KD.Fi24Net.NW)
    (List.flatten (List.replicate (5 * 8) P80_81b_rw1)) 378 = true := by quickRfl
theorem P80_81b_fixok12 : CFSG.KC.Fi24FixP.fixOK (CFSG.KC.Fi24NetPt.planeL CFSG.KD.Fi24Net.NW)
    (List.flatten (List.replicate (5 * 12) P80_81b_rw1)) 504 = true := by quickRfl

end CFSG.LeanEval.Ore.Fi24S
