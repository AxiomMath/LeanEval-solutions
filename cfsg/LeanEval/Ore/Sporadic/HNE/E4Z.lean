module

public import LeanEval.Ore.Sporadic.HNE.E4Eng2

set_option maxRecDepth 100000

/-!
# `C(2B)`: kernel checks for the central involution `z`
-/

public section

namespace CFSG.LeanEval.Ore.HNE

open Matrix CFSG.Sporadic.HNSchreier CFSG.LeanEval.Ore.HNW CFSG.LeanEval.Ore.HNData CFSG.KC.Ord
  CFSG.KS.SporSch.LyM CFSG.Sporadic.He.Native CFSG.Sporadic.HNSchreier.Native CFSG.KD.OrdHN
  CFSG.Sporadic.LySchreier

/-- the packed matrix of `z` -/
@[expose] noncomputable def PZ : ℕ := PW Gh GhI zW

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem zc0_ok : mul PZ Eh0 = mul Eh0 PZ := by unfold PZ mul PW Eh0; decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem zc1_ok : mul PZ Eh1 = mul Eh1 PZ := by unfold PZ mul PW Eh1; decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem zsq_ok : mul PZ PZ = ONE := by unfold PZ mul PW; decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem ztr_ok : trD 133 PZ % 5 = 0 := by unfold PZ PW; decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem atr_ok : trD 133 pA % 5 = 1 := by unfold pA; decide +kernel

end CFSG.LeanEval.Ore.HNE
