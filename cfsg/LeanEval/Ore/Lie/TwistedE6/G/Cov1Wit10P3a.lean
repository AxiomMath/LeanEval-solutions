module

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1WitData


public section

namespace CFSG.LeanEval.Ore.ThreeFpf

set_option maxRecDepth 100000 in
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem cov1T10P3_0 : (cov1T10P3.getD 0 WEntry.dflt).okS cov1Word10 := by
  decide +kernel

set_option maxRecDepth 100000 in
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem cov1T10P3_1 : (cov1T10P3.getD 1 WEntry.dflt).okS cov1Word10 := by
  decide +kernel

set_option maxRecDepth 100000 in
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem cov1T10P3_2 : (cov1T10P3.getD 2 WEntry.dflt).okS cov1Word10 := by
  decide +kernel

set_option maxRecDepth 100000 in
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem cov1T10P3_3 : (cov1T10P3.getD 3 WEntry.dflt).okS cov1Word10 := by
  decide +kernel

end CFSG.LeanEval.Ore.ThreeFpf
