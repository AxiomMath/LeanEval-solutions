module

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1WitData


public section

namespace CFSG.LeanEval.Ore.ThreeFpf

set_option maxRecDepth 100000 in
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem cov1T7N1_6 : (cov1T7N1.getD 6 WEntry.dflt).okS cov1Word7 := by
  decide +kernel

set_option maxRecDepth 100000 in
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem cov1T7N1_7 : (cov1T7N1.getD 7 WEntry.dflt).okS cov1Word7 := by
  decide +kernel

end CFSG.LeanEval.Ore.ThreeFpf
