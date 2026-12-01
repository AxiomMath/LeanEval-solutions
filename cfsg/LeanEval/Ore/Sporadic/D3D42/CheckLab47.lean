module

public import LeanEval.Ore.Sporadic.D3D42.Data
public import LeanEval.Ore.Sporadic.D3D42.LabRow
public import LeanEval.Ore.Sporadic.CertKit.Decomp

public section

namespace CFSG.LeanEval.Ore.CertKit.D3D42

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem labChunk_47 : (List.range' 752 16).all labRow = true := by decide +kernel

end CFSG.LeanEval.Ore.CertKit.D3D42
