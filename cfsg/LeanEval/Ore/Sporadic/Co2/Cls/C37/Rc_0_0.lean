module

public import LeanEval.Ore.Sporadic.Co2.Cls.C37.Data

public section

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.Co2M.C37

open CFSG.Sporadic.SmallF2 CFSG.Sporadic.SmallF2.Native

theorem rc_0_0 : (List.range' 0 (2300 - 0)).all (kRefOK DD Std.cd0 Mt kdata 0) = true := by decide +kernel

end CFSG.LeanEval.Ore.Co2M.C37
