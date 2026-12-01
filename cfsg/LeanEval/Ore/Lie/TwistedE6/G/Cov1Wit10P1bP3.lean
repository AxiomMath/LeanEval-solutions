module

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1WitData


public section

namespace CFSG.LeanEval.Ore.ThreeFpf

set_option maxRecDepth 100000 in
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem cov1T10P1_18 : (cov1T10P1.getD 18 WEntry.dflt).okS cov1Word10 := by
  decide +kernel

set_option maxRecDepth 100000 in
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem cov1T10P1_19 : (cov1T10P1.getD 19 WEntry.dflt).okS cov1Word10 := by
  decide +kernel

end CFSG.LeanEval.Ore.ThreeFpf
