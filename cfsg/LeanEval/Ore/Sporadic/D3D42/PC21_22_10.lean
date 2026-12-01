module

public import Mathlib.Tactic.IntervalCases
public import LeanEval.Ore.Sporadic.D3D42.Data
public import LeanEval.Ore.Sporadic.D3D42.PairSplit

public section

namespace CFSG.LeanEval.Ore.CertKit.D3D42

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pc_21_22_10 : ((((data.cfgK 21 22).Ts 0).drop (32 * 10)).take 32).all (fun t => data.pairT 21 22 t == 0) = true := by decide +kernel

end CFSG.LeanEval.Ore.CertKit.D3D42
