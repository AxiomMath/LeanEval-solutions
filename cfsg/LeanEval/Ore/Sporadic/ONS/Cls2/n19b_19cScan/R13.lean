module

public import LeanEval.Ore.Sporadic.ONS.Cls2.n19b_19cDef

set_option maxRecDepth 100000

public section
namespace CFSG.LeanEval.Ore.ONS.n19b_19c

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem scan13 : scanNRange (frcE e1 e2) cs ck 130000 10000 = true := by decide +kernel

end CFSG.LeanEval.Ore.ONS.n19b_19c
