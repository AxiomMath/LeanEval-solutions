module

public import LeanEval.Ore.Sporadic.HNE.Conv
public import LeanEval.Ore.Sporadic.HNE.E4Eng
public import LeanEval.Ore.Sporadic.HNE.E4Cols
public import LeanEval.Ore.Sporadic.HNE.E4Defs

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.HNE

open CFSG.LeanEval.Ore.Sporadic CFSG.Sporadic.He.Native CFSG.Sporadic.HNSchreier
  CFSG.LeanEval.Ore.HNW CFSG.KS.SporSch.LyM CFSG.LeanEval.Ore.HNData

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem cols1_ok : colsOK Eh1 Cl1 = true := by decide +kernel

end CFSG.LeanEval.Ore.HNE
