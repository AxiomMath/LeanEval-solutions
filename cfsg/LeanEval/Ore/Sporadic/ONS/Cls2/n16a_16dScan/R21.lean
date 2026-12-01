module

public import LeanEval.Ore.Sporadic.ONS.Cls2.n16a_16dDef

set_option maxRecDepth 100000

public section
namespace CFSG.LeanEval.Ore.ONS.n16a_16d

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem scan21 : scanNRange (frcE e1 e2) cs ck 210000 10000 = true := by decide +kernel

end CFSG.LeanEval.Ore.ONS.n16a_16d
