module

public import LeanEval.Ore.Sporadic.Co2.Cls.C12.Data

public section

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.Co2M.C12

open CFSG.Sporadic.SmallF2 CFSG.Sporadic.SmallF2.Native

theorem ke_1_7 : (List.range' 1400 (1408 - 1400)).all (kEntI DD cd kdata 1) = true := by decide +kernel

end CFSG.LeanEval.Ore.Co2M.C12
