module

public import LeanEval.Ore.Sporadic.Co2.Cls.C41.Data

public section

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.Co2M.C41

open CFSG.Sporadic.SmallF2 CFSG.Sporadic.SmallF2.Native

theorem sp_0_2_r_200_10 : (List.range' 317 (670 - 317)).all (fun c => refS 7 (kidS (pathS_0_2 [200]) c)) = true := by decide +kernel

end CFSG.LeanEval.Ore.Co2M.C41
