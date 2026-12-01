module

public import LeanEval.Ore.Sporadic.D3D42.Data
public import LeanEval.Ore.Sporadic.D3D42.ClassSplit

public section

namespace CFSG.LeanEval.Ore.CertKit.D3D42

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pairRow_13 : (List.range data.K).all (fun k => !decide (13 < k) || data.pairOK 13 k) = true := by decide +kernel

end CFSG.LeanEval.Ore.CertKit.D3D42
