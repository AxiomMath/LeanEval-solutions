module

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfTab

/-!
# Structural checks of the `q = 3` witness tables (T3-F)

Letters of the source words are admissible and of level `0` at node `1`; the tables `wA1 … wB3` are
well-formed and cover all root elements of layers `1, 2, 3` of `NegRadN (nf 1)`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ThreeFpf

open CFSG.LieType.Steinberg.TwistedE6 CFSG.LeanEval.Ore.TwistedE6Core

theorem srcA_good : ∀ l ∈ srcWordA, Good l ∧ lvl l.1 = 0 := by decide +kernel
theorem srcB_good : ∀ l ∈ srcWordB, Good l ∧ lvl l.1 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem tabA_A1 : TabA (-1) 1 wA1 := by decide +kernel
set_option maxRecDepth 100000 in
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem tabB_A1 : TabB (-1) 1 wA1 := by decide +kernel
set_option maxRecDepth 100000 in
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem tabA_A2 : TabA (-1) 2 wA2 := by decide +kernel
set_option maxRecDepth 100000 in
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem tabB_A2 : TabB (-1) 2 wA2 := by decide +kernel
set_option maxRecDepth 100000 in
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem tabA_A3 : TabA (-1) 3 wA3 := by decide +kernel
set_option maxRecDepth 100000 in
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem tabB_A3 : TabB (-1) 3 wA3 := by decide +kernel
set_option maxRecDepth 100000 in
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem tabA_B1 : TabA (-1) 1 wB1 := by decide +kernel
set_option maxRecDepth 100000 in
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem tabB_B1 : TabB (-1) 1 wB1 := by decide +kernel
set_option maxRecDepth 100000 in
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem tabA_B2 : TabA (-1) 2 wB2 := by decide +kernel
set_option maxRecDepth 100000 in
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem tabB_B2 : TabB (-1) 2 wB2 := by decide +kernel
set_option maxRecDepth 100000 in
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem tabA_B3 : TabA (-1) 3 wB3 := by decide +kernel
set_option maxRecDepth 100000 in
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem tabB_B3 : TabB (-1) 3 wB3 := by decide +kernel

theorem negwtN1_apply {k : Type} [Field k] {θ : k →+* k}
    (β : Fin (twistedDatum k θ).rank → ℤ) : (-wtN (nf 1)) β = (-1) * β (nf 1) := by
  rw [neg_one_mul]; rfl

end CFSG.LeanEval.Ore.ThreeFpf
