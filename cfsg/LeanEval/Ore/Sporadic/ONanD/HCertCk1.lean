module

public import LeanEval.Ore.Sporadic.ONanD.HCertBase

public section

set_option maxRecDepth 1000000

namespace CFSG.LeanEval.Ore.ONanD

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem conjCheck_5 : conjCheck 5 = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem conjCheck_6 : conjCheck 6 = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem conjCheck_7 : conjCheck 7 = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem conjCheck_8 : conjCheck 8 = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem conjCheck_9 : conjCheck 9 = true := by decide +kernel


end CFSG.LeanEval.Ore.ONanD
