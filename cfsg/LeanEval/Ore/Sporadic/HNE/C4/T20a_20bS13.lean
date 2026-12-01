module

public import LeanEval.Ore.Sporadic.HNE.C4.C20aD
public import LeanEval.Ore.Sporadic.HNE.C4.C20bD
public import LeanEval.Ore.Sporadic.HNE.Twin

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.HNE

open CFSG.LeanEval.Ore.Sporadic CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.HNSchreier
  CFSG.LeanEval.Ore.HNW CFSG.LeanEval.Ore.HNData CFSG.Sporadic.LySchreier CFSG.KC.Ord
  CFSG.KS.SporSch.LyM CFSG.Sporadic.He.Native CFSG.Sporadic.HNSchreier.Native CFSG.KD.OrdHN

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem zr20a_20b_13 : zeroRange 20 cs20a cs20b 1690 130 = true := by decide +kernel

end CFSG.LeanEval.Ore.HNE
