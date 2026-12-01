module

public import LeanEval.Ore.Sporadic.HNE.Conv
public import LeanEval.Ore.Sporadic.HNE.E4Eng

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.HNE

open CFSG.LeanEval.Ore.Sporadic CFSG.Sporadic.He.Native CFSG.Sporadic.HNSchreier
  CFSG.LeanEval.Ore.HNW CFSG.KS.SporSch.LyM CFSG.LeanEval.Ore.HNData

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem eng0_ok : PW Gab GabI (hWord 4 0) = Eh0 := by decide +kernel

end CFSG.LeanEval.Ore.HNE
