module

public import LeanEval.Ore.Sporadic.J4C.Tab

public section

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.J4C

theorem cnt_ok : CNTS = [1980, 336, 4] := by decide +kernel
theorem shape_ok : shapeOK = true := by decide +kernel
theorem fix_ok : fixOK = true := by decide +kernel
theorem pos_ok : posOK = true := by decide +kernel
theorem base_ok : baseOK = true := by decide +kernel

end CFSG.LeanEval.Ore.J4C
