module

public import LeanEval.Ore.Sporadic.E6Two.Data
public import LeanEval.Ore.Sporadic.CertKit.Decomp
public import LeanEval.Ore.Sporadic.CertKit.Cover

public section

namespace CFSG.LeanEval.Ore.CertKit.E6Two

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem labInvOK_true : data.labInvOK = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem coverOK_true : data.coverOK = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem TsOK_true : data.TsOK = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem fxOK_true : data.fxOK = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem decompOK_true : data.decompOK = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem repOKf_all : (List.range data.K).all (data.repOKf fNode) = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem realOK_true : data.realOK fNode RNode = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem sumOK_true : data.sumOK = true := by decide +kernel

end CFSG.LeanEval.Ore.CertKit.E6Two
