module

public import LeanEval.Ore.Sporadic.ONanD.HCertBase

public section

set_option maxRecDepth 1000000

namespace CFSG.LeanEval.Ore.ONanD

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem conjCheck_15 : conjCheck 15 = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem conjCheck_16 : conjCheck 16 = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem conjCheck_17 : conjCheck 17 = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem conjCheck_18 : conjCheck 18 = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem conjCheck_19 : conjCheck 19 = true := by decide +kernel


end CFSG.LeanEval.Ore.ONanD
