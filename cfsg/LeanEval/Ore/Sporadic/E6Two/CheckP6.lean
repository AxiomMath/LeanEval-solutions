module

public import LeanEval.Ore.Sporadic.E6Two.Data
public import LeanEval.Ore.Sporadic.CertKit.Decomp

public section

namespace CFSG.LeanEval.Ore.CertKit.E6Two

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pairRow_36 : (List.range data.K).all (fun k => !decide (36 < k) || data.pairOK 36 k) = true := by decide +kernel


end CFSG.LeanEval.Ore.CertKit.E6Two
