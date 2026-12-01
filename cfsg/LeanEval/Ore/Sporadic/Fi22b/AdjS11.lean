module

public import LeanEval.Ore.Sporadic.Fi22b.AdjDefs

public section

namespace CFSG.LeanEval.Ore.Fi22S

theorem adjShard_11 : adjShard 3300 210 = true := by
  set_option maxRecDepth 100000 in
  -- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
  set_option maxHeartbeats 0 in
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
