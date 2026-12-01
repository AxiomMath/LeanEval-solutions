module

public import LeanEval.Ore.Sporadic.HNE.E4ChainDefs
public import LeanEval.Ore.Sporadic.HNE.E4ChainData
public import LeanEval.Ore.Sporadic.HNE.E4Tab

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.HNE

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pos_ok : chkPos LTab ParT LabT PosT = true := by decide +kernel


end CFSG.LeanEval.Ore.HNE
