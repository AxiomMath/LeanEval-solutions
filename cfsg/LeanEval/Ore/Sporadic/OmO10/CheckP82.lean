module

public import LeanEval.Ore.Sporadic.OmO10.Data
public import LeanEval.Ore.Sporadic.CertKitOm.Decomp
public import LeanEval.Ore.Sporadic.CertKitOm.Roots
public import Mathlib.Tactic.IntervalCases

public section

set_option maxRecDepth 1000000

namespace CFSG.LeanEval.Ore.CertKitOm.OmO10

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pairRow_82 : (List.range data.K).all (fun k => !decide (82 < k) || decide (k ∈ ([83] : List ℕ)) || data.sepOK 82 k || data.pairOK 82 k) = true := by decide +kernel

end CFSG.LeanEval.Ore.CertKitOm.OmO10
