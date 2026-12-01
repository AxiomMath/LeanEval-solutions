module

public import LeanEval.Ore.Sporadic.HNC2A.QData
public import LeanEval.Ore.Sporadic.HNC2A.QPts
public import LeanEval.Ore.Sporadic.HNC2A.Pts
public import LeanEval.Ore.Sporadic.HNC2A.EqDefs

public section

namespace CFSG.LeanEval.Ore.HNC2A

open CFSG.LeanEval.Ore.CertKitFast.HNC2A.Q (data)

set_option maxRecDepth 1000000

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem actB_true : actB ptL k2w 11 data.CB = true := by decide +kernel

end CFSG.LeanEval.Ore.HNC2A
