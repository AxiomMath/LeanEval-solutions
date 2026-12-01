module

public import LeanEval.Ore.Sporadic.ONS.Cls2.c16bDef

set_option maxRecDepth 100000

public section
namespace CFSG.LeanEval.Ore.ONS.c16b

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem scan21 : scanRange (frcE e1 e2) cs A0 210000 10000 = true := by decide +kernel

end CFSG.LeanEval.Ore.ONS.c16b
