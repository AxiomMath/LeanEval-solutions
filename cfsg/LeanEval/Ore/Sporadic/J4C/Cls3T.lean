module

public import LeanEval.Ore.Sporadic.J4C.Cls3

public section

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.J4C

theorem cls_all : (List.range 64).all (fun k => clsChk (k + 1)) = true := by decide +kernel

end CFSG.LeanEval.Ore.J4C
