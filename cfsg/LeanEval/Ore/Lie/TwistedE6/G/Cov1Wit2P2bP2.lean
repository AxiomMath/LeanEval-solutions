module

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1WitData


public section

namespace CFSG.LeanEval.Ore.ThreeFpf

set_option maxRecDepth 100000 in
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem cov1T2P2_16 : (cov1T2P2.getD 16 WEntry.dflt).okS cov1Word2 := by
  decide +kernel

set_option maxRecDepth 100000 in
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem cov1T2P2_17 : (cov1T2P2.getD 17 WEntry.dflt).okS cov1Word2 := by
  decide +kernel

end CFSG.LeanEval.Ore.ThreeFpf
