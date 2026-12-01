module

public import LeanEval.Ore.Sporadic.HNC2A.QData
public import LeanEval.Ore.Sporadic.HNC2A.PermW

public section

namespace CFSG.LeanEval.Ore.HNC2A

open CFSG.LeanEval.Ore.CertKitFast.HNC2A.Q (data)

set_option maxRecDepth 1000000

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pOK_A : pOKw 11 data.n data.CA data.CAi = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pOK_B : pOKw 11 data.n data.CB data.CBi = true := by decide +kernel

end CFSG.LeanEval.Ore.HNC2A
