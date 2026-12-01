module

public import LeanEval.Ore.Sporadic.Co2.Cls.C12.Data

public section

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.Co2M.C12

open CFSG.Sporadic.SmallF2 CFSG.Sporadic.SmallF2.Native

theorem sp_0_2_r_1034_4 : (List.range' 293 (553 - 293)).all (fun c => refS 8 (kidS (pathS_0_2 [1034]) c)) = true := by decide +kernel

end CFSG.LeanEval.Ore.Co2M.C12
