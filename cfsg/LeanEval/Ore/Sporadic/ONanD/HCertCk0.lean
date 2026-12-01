module

public import LeanEval.Ore.Sporadic.ONanD.HCertBase

public section

set_option maxRecDepth 1000000

namespace CFSG.LeanEval.Ore.ONanD

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem conjCheck_0 : conjCheck 0 = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem conjCheck_1 : conjCheck 1 = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem conjCheck_2 : conjCheck 2 = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem conjCheck_3 : conjCheck 3 = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem conjCheck_4 : conjCheck 4 = true := by decide +kernel


end CFSG.LeanEval.Ore.ONanD
