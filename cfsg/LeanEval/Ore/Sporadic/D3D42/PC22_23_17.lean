module

public import Mathlib.Tactic.IntervalCases
public import LeanEval.Ore.Sporadic.D3D42.Data
public import LeanEval.Ore.Sporadic.D3D42.PairSplit

public section

namespace CFSG.LeanEval.Ore.CertKit.D3D42

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pc_22_23_17 : ((((data.cfgK 22 23).Ts 0).drop (32 * 17)).take 32).all (fun t => data.pairT 22 23 t == 0) = true := by decide +kernel

end CFSG.LeanEval.Ore.CertKit.D3D42
