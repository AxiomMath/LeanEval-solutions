module

public import LeanEval.Ore.Sporadic.OmM8.Data
public import LeanEval.Ore.Sporadic.CertKitOm.Decomp

public section

namespace CFSG.LeanEval.Ore.CertKitOm.OmM8

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pairRow_0 : (List.range data.K).all (fun k => !decide (0 < k) || data.pairOK 0 k) = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pairRow_1 : (List.range data.K).all (fun k => !decide (1 < k) || data.pairOK 1 k) = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pairRow_2 : (List.range data.K).all (fun k => !decide (2 < k) || data.pairOK 2 k) = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pairRow_3 : (List.range data.K).all (fun k => !decide (3 < k) || data.pairOK 3 k) = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pairRow_4 : (List.range data.K).all (fun k => !decide (4 < k) || data.pairOK 4 k) = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pairRow_5 : (List.range data.K).all (fun k => !decide (5 < k) || data.pairOK 5 k) = true := by decide +kernel


end CFSG.LeanEval.Ore.CertKitOm.OmM8
