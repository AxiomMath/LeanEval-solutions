module

public import LeanEval.Ore.Sporadic.HNE.C4.C10eD
public import LeanEval.Ore.Sporadic.HNE.Cls4

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.HNE

open CFSG.LeanEval.Ore.Sporadic CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.HNSchreier
  CFSG.LeanEval.Ore.HNW CFSG.LeanEval.Ore.HNData CFSG.Sporadic.LySchreier CFSG.KC.Ord
  CFSG.KS.SporSch.LyM CFSG.Sporadic.He.Native CFSG.Sporadic.HNSchreier.Native CFSG.KD.OrdHN

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem srch10e_hi : nodeRange 10 cs10e A10e 1 0 192 = true ∧ nodeRange 10 cs10e A10e 2 0 10 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.HNE
