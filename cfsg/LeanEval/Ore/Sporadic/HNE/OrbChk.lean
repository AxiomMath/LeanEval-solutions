module

public import LeanEval.Ore.Sporadic.HNE.OrbDefs
public import LeanEval.Ore.Sporadic.HNE.OrbData
public import LeanEval.Ore.Sporadic.HNE.E4ChainData
public import LeanEval.Ore.Sporadic.HNE.E4Tab

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.HNE

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pos0_ok : chkPos0 LTab ParT LabT PosT = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem r0_ok : chkR0 LTab R0T = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem labs_ok : chkLabs LabT = true := by decide +kernel

end CFSG.LeanEval.Ore.HNE
