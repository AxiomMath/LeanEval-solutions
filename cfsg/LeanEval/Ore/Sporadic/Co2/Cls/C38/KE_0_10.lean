module

public import LeanEval.Ore.Sporadic.Co2.Cls.C38.Data

public section

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.Co2M.C38

open CFSG.Sporadic.SmallF2 CFSG.Sporadic.SmallF2.Native

theorem ke_0_10 : (List.range' 2000 (2200 - 2000)).all (kEntI DD Std.cd0 kdata 0) = true := by decide +kernel

end CFSG.LeanEval.Ore.Co2M.C38
