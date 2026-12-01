module

public import LeanEval.Ore.Sporadic.HNC2A.EqDefs

/-!
# HN, the block `C(2A)`: kernel checks of the word identities
-/

public section

set_option maxRecDepth 1000000

namespace CFSG.LeanEval.Ore.HNC2A

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem eq_z1 : eqB (zW ++ k1w) (k1w ++ zW) = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem eq_z2 : eqB (zW ++ k2w) (k2w ++ zW) = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem eq_zsq : eqB (zW ++ zW) [] = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem ne_z : neB zW = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem eq_p10 : eqB (kExp (rep cand10a 5)) zW = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem eq_p22 : eqB (kExp (rep cand22a 11)) zW = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem eq_p40a : eqB (kExp (rep cand40a 20)) zW = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem eq_p40b : eqB (kExp (rep cand40b 20)) zW = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem ne_a8 : neB (kExp (rep cand40a 8)) = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem eq_W1 : eqB (kExp cand8a ++ kExp yW) (kExp yW ++ kExp cand8a ++ zW) = true := by
  decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem eq_W2 : eqB (kExp (rep cand40a 21) ++ kExp wW) (kExp wW ++ kExp cand40b) = true := by
  decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem eq_xz : eqB ([0] ++ xzW) (xzW ++ zW) = true := by decide +kernel

theorem xzW_lt : ∀ l ∈ xzW, l < 4 := by decide

end CFSG.LeanEval.Ore.HNC2A
