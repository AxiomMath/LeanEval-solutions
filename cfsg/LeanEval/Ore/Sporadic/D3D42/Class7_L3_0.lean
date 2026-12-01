module

public import Mathlib.Tactic.IntervalCases
public import LeanEval.Ore.Sporadic.D3D42.Data
public import LeanEval.Ore.Sporadic.D3D42.ClassSplit

public section

namespace CFSG.LeanEval.Ore.CertKit.D3D42

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem cl7_3_0 : ((((data.cfgK 7 7).Ts 3).drop (1000 * 0)).take 1000).all (data.classT 7 3) = true := by decide +kernel

end CFSG.LeanEval.Ore.CertKit.D3D42
