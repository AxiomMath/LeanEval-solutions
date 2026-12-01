module

public import LeanEval.Ore.Lie.GLCore.S3Tab

public section

namespace CFSG.LeanEval.Ore.GLCore

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem s3chunkB11_ok : ∀ L ∈ s3chunkB 11, Chk5 L := by decide +kernel

end CFSG.LeanEval.Ore.GLCore
