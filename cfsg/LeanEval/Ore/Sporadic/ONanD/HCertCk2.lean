module

public import LeanEval.Ore.Sporadic.ONanD.HCertBase

public section

set_option maxRecDepth 1000000

namespace CFSG.LeanEval.Ore.ONanD

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem conjCheck_10 : conjCheck 10 = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem conjCheck_11 : conjCheck 11 = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem conjCheck_12 : conjCheck 12 = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem conjCheck_13 : conjCheck 13 = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem conjCheck_14 : conjCheck 14 = true := by decide +kernel


end CFSG.LeanEval.Ore.ONanD
