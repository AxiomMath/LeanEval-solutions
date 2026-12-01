module

public import LeanEval.Ore.Sporadic.OmM8.Data
public import LeanEval.Ore.Sporadic.CertKitOm.Decomp

public section

namespace CFSG.LeanEval.Ore.CertKitOm.OmM8

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pairRow_36 : (List.range data.K).all (fun k => !decide (36 < k) || data.pairOK 36 k) = true := by decide +kernel


end CFSG.LeanEval.Ore.CertKitOm.OmM8
