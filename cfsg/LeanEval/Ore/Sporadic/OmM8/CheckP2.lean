module

public import LeanEval.Ore.Sporadic.OmM8.Data
public import LeanEval.Ore.Sporadic.CertKitOm.Decomp

public section

namespace CFSG.LeanEval.Ore.CertKitOm.OmM8

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pairRow_12 : (List.range data.K).all (fun k => !decide (12 < k) || data.pairOK 12 k) = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pairRow_13 : (List.range data.K).all (fun k => !decide (13 < k) || data.pairOK 13 k) = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pairRow_14 : (List.range data.K).all (fun k => !decide (14 < k) || data.pairOK 14 k) = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pairRow_15 : (List.range data.K).all (fun k => !decide (15 < k) || data.pairOK 15 k) = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pairRow_16 : (List.range data.K).all (fun k => !decide (16 < k) || data.pairOK 16 k) = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pairRow_17 : (List.range data.K).all (fun k => !decide (17 < k) || data.pairOK 17 k) = true := by decide +kernel


end CFSG.LeanEval.Ore.CertKitOm.OmM8
