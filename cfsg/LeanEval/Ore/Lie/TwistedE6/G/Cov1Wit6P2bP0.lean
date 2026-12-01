module

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1WitData


public section

namespace CFSG.LeanEval.Ore.ThreeFpf

set_option maxRecDepth 100000 in
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem cov1T6P2_12 : (cov1T6P2.getD 12 WEntry.dflt).okS cov1Word6 := by
  decide +kernel

set_option maxRecDepth 100000 in
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem cov1T6P2_13 : (cov1T6P2.getD 13 WEntry.dflt).okS cov1Word6 := by
  decide +kernel

end CFSG.LeanEval.Ore.ThreeFpf
