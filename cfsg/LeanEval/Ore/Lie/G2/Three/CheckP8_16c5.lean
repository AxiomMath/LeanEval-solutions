module

public import LeanEval.Ore.Lie.G2.Three.Chunks

public section

namespace CFSG.LeanEval.Ore.G2S

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem chunk_8_16_5 : chunkSum 8 16 (100 * 5) 100 = 0 := by decide +kernel

end CFSG.LeanEval.Ore.G2S
