module

public import LeanEval.Ore.Sporadic.ONanD.HCertBase

public section

set_option maxRecDepth 1000000

namespace CFSG.LeanEval.Ore.ONanD

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem conjCheck_20 : conjCheck 20 = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem conjCheck_21 : conjCheck 21 = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem conjCheck_22 : conjCheck 22 = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem conjCheck_23 : conjCheck 23 = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem conjCheck_24 : conjCheck 24 = true := by decide +kernel


end CFSG.LeanEval.Ore.ONanD
