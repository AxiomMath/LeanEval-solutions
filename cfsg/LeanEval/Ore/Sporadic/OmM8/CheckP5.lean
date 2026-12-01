module

public import LeanEval.Ore.Sporadic.OmM8.Data
public import LeanEval.Ore.Sporadic.CertKitOm.Decomp

public section

namespace CFSG.LeanEval.Ore.CertKitOm.OmM8

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pairRow_30 : (List.range data.K).all (fun k => !decide (30 < k) || data.pairOK 30 k) = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pairRow_31 : (List.range data.K).all (fun k => !decide (31 < k) || data.pairOK 31 k) = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pairRow_32 : (List.range data.K).all (fun k => !decide (32 < k) || data.pairOK 32 k) = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pairRow_33 : (List.range data.K).all (fun k => !decide (33 < k) || data.pairOK 33 k) = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pairRow_34 : (List.range data.K).all (fun k => !decide (34 < k) || data.pairOK 34 k) = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pairRow_35 : (List.range data.K).all (fun k => !decide (35 < k) || data.pairOK 35 k) = true := by decide +kernel


end CFSG.LeanEval.Ore.CertKitOm.OmM8
