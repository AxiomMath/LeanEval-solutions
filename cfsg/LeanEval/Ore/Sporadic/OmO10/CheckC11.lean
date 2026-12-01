module

public import LeanEval.Ore.Sporadic.OmO10.Data
public import LeanEval.Ore.Sporadic.CertKitOm.Decomp
public import LeanEval.Ore.Sporadic.CertKitOm.Roots
public import Mathlib.Tactic.IntervalCases

public section

set_option maxRecDepth 1000000

namespace CFSG.LeanEval.Ore.CertKitOm.OmO10

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem classOK_88 : data.classOK 88 = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem classOK_89 : data.classOK 89 = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem classOK_90 : data.classOK 90 = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem classOK_91 : data.classOK 91 = true := by decide +kernel


end CFSG.LeanEval.Ore.CertKitOm.OmO10
