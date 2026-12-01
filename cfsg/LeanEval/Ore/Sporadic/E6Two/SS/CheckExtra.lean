module

public import LeanEval.Ore.Sporadic.E6Two.SSData
public import LeanEval.Ore.Sporadic.E6Two.GenCodes

public section

namespace CFSG.LeanEval.Ore.E6Two.SSD

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem fixOK_true : data.fixOK = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem distOK_true : data.distOK = true := by decide +kernel

theorem len0 : data.lenT 0 = 119 := by decide +kernel

theorem m_eq : data.m = 7 := rfl

theorem X_take : data.X.take 24 = genCode := by decide +kernel

end CFSG.LeanEval.Ore.E6Two.SSD
