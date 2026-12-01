module

public import LeanEval.Ore.Sporadic.Co2.Cls.C21.Data

public section

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.Co2M.C21

open CFSG.Sporadic.SmallF2 CFSG.Sporadic.SmallF2.Native

theorem ke_1_4 : (List.range' 800 (891 - 800)).all (kEntI DD Std.cd0 kdata 1) = true := by decide +kernel

end CFSG.LeanEval.Ore.Co2M.C21
