module

public import LeanEval.Ore.Sporadic.E6Two.Data
public import LeanEval.Ore.Sporadic.CertKit.Decomp

public section

namespace CFSG.LeanEval.Ore.CertKit.E6Two

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pairRow_24 : (List.range data.K).all (fun k => !decide (24 < k) || data.pairOK 24 k) = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pairRow_25 : (List.range data.K).all (fun k => !decide (25 < k) || data.pairOK 25 k) = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pairRow_26 : (List.range data.K).all (fun k => !decide (26 < k) || data.pairOK 26 k) = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pairRow_27 : (List.range data.K).all (fun k => !decide (27 < k) || data.pairOK 27 k) = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pairRow_28 : (List.range data.K).all (fun k => !decide (28 < k) || data.pairOK 28 k) = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pairRow_29 : (List.range data.K).all (fun k => !decide (29 < k) || data.pairOK 29 k) = true := by decide +kernel


end CFSG.LeanEval.Ore.CertKit.E6Two
