module

public import LeanEval.Ore.Sporadic.Co2.Cls.C06.Data

public section

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.Co2M.C06

open CFSG.Sporadic.SmallF2 CFSG.Sporadic.SmallF2.Native

theorem commOK : mmL (evalWL DD wy) (mmL (evalWL DD wx) (evalWL DD kdata.rw)) = mmL (evalWL DD wx) (evalWL DD wy) := by decide +kernel
theorem sigOK : sigL DD (Y0of Std.cd0) (evalWL DD kdata.rw) = sigLit := by decide +kernel
theorem cntOK : (List.range 6).map (kCount Std.cd0 kdata) = cnts := by decide +kernel

end CFSG.LeanEval.Ore.Co2M.C06
