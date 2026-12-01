module

public import LeanEval.Ore.Sporadic.HeC.Fin.Defs
public import LeanEval.Ore.Sporadic.HeC.FinalLem
public import LeanEval.Ore.Sporadic.HeC.Cls

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

namespace CFSG.LeanEval.Ore.HeC

open Equiv CFSG.LeanEval.Ore.CertKitBig

@[expose] def CNTP0 : List (ℕ × ℕ × ℕ × ℕ) := [(0, 21, 1, 0), (1, 5, 1, 0), (2, 28, 1, 0), (3, 27, 1, 0), (3, 30, 1, 0), (4, 29, 1, 0), (6, 7, 1, 3), (6, 18, 1, 1)]

theorem cntchunk0 : CNTP0.all cntOK = true := by decide +kernel

end CFSG.LeanEval.Ore.HeC
