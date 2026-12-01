module

public import LeanEval.Ore.Sporadic.HNE.E4Tab
public import LeanEval.Ore.Sporadic.HNE.E4Cols
public import LeanEval.Ore.Sporadic.HNE.E4Defs

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.HNE

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem act0_ok : actOK Cl0 VT PT0 = true := by decide +kernel

end CFSG.LeanEval.Ore.HNE
