module

public import Mathlib.Tactic.IntervalCases
public import LeanEval.Ore.Sporadic.D3D42.Data

public section

namespace CFSG.LeanEval.Ore.CertKit.D3D42

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pair_21_27 : data.pairOK 21 27 = true := by decide +kernel

end CFSG.LeanEval.Ore.CertKit.D3D42
