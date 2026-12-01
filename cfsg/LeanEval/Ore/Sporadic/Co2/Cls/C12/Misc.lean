module

public import LeanEval.Ore.Sporadic.Co2.Cls.C12.Data
public import LeanEval.Ore.Sporadic.Co2.Std.Data

public section

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.Co2M.C12

open CFSG.Sporadic.SmallF2 CFSG.Sporadic.SmallF2.Native

theorem commOK : mmL (evalWL DD wy) (mmL (evalWL DD wx) (evalWL DD kdata.rw)) = mmL (evalWL DD wx) (evalWL DD wy) := by decide +kernel
theorem sigOK : sigL DD (Y0of cd) (evalWL DD kdata.rw) = sigLit := by decide +kernel
theorem cntOK : (List.range 7).map (kCount cd kdata) = cnts := by decide +kernel
theorem lensOK : (List.range 7).map (fun k => (cd.Ts.getD k []).length) = lens := by decide +kernel
theorem memOK : cd.bs.getD 0 0 ∈ Y0of Std.cd0 := by decide +kernel
theorem y0lenOK : (Y0of cd).length = (Y0of Std.cd0).length := by decide +kernel

end CFSG.LeanEval.Ore.Co2M.C12
