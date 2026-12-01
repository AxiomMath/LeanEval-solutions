module

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1WitData


public noncomputable section

namespace CFSG.LeanEval.Ore.ThreeFpf

open CFSG.LieType.Steinberg.TwistedE6 CFSG.LeanEval.Ore.TwistedE6Core

theorem cov1Word10_good : ∀ l ∈ cov1Word10, Good l ∧ lvl l.1 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem cov1T10P1_tabA : TabA (1) 1 cov1T10P1 := by decide +kernel

set_option maxRecDepth 100000 in
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem cov1T10P1_tabB : TabB (1) 1 cov1T10P1 := by decide +kernel

set_option maxRecDepth 100000 in
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem cov1T10P2_tabA : TabA (1) 2 cov1T10P2 := by decide +kernel

set_option maxRecDepth 100000 in
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem cov1T10P2_tabB : TabB (1) 2 cov1T10P2 := by decide +kernel

set_option maxRecDepth 100000 in
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem cov1T10P3_tabA : TabA (1) 3 cov1T10P3 := by decide +kernel

set_option maxRecDepth 100000 in
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem cov1T10P3_tabB : TabB (1) 3 cov1T10P3 := by decide +kernel

end CFSG.LeanEval.Ore.ThreeFpf
