module

public import LeanEval.Ore.Sporadic.ONS.Cls2.n20a_20bDef

set_option maxRecDepth 100000

public section
namespace CFSG.LeanEval.Ore.ONS.n20a_20b

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem scan11 : scanNRange (frcE e1 e2) cs ck 110000 10000 = true := by decide +kernel

end CFSG.LeanEval.Ore.ONS.n20a_20b
