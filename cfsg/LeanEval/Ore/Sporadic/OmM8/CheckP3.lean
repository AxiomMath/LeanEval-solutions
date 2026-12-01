module

public import LeanEval.Ore.Sporadic.OmM8.Data
public import LeanEval.Ore.Sporadic.CertKitOm.Decomp

public section

namespace CFSG.LeanEval.Ore.CertKitOm.OmM8

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pairRow_18 : (List.range data.K).all (fun k => !decide (18 < k) || data.pairOK 18 k) = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pairRow_19 : (List.range data.K).all (fun k => !decide (19 < k) || data.pairOK 19 k) = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pairRow_20 : (List.range data.K).all (fun k => !decide (20 < k) || data.pairOK 20 k) = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pairRow_21 : (List.range data.K).all (fun k => !decide (21 < k) || data.pairOK 21 k) = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pairRow_22 : (List.range data.K).all (fun k => !decide (22 < k) || data.pairOK 22 k) = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pairRow_23 : (List.range data.K).all (fun k => !decide (23 < k) || data.pairOK 23 k) = true := by decide +kernel


end CFSG.LeanEval.Ore.CertKitOm.OmM8
