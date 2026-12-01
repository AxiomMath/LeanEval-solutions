module

public import LeanEval.Ore.Sporadic.HNE.E4ChainDefs
public import LeanEval.Ore.Sporadic.HNE.E4ChainData
public import LeanEval.Ore.Sporadic.HNE.E4Tab

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.HNE

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem let_ok : chkLet LTab = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem def_ok : chkDef LTab PT0 PT1 LDef = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem shape_ok : chkShape ParT LabT = true := by decide +kernel


end CFSG.LeanEval.Ore.HNE
