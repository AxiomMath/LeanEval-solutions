module

public import LeanEval.Ore.Lie.G2.Three.Final

public section

namespace CFSG.LeanEval.Ore.G2S

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pairChunk8_1 : ∀ k < 22, 12 ≤ k → k < 15 → pairOK 8 k = true := by decide +kernel

end CFSG.LeanEval.Ore.G2S
