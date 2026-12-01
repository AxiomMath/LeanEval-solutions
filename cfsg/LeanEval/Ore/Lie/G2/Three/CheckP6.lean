module

public import LeanEval.Ore.Lie.G2.Three.Final

public section

namespace CFSG.LeanEval.Ore.G2S

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pairRow_6 : (List.range 22).all (fun k => !decide (6 < k) || pairOK 6 k) = true := by decide +kernel

end CFSG.LeanEval.Ore.G2S
