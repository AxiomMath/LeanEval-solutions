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

@[expose] def CNTP1 : List (ℕ × ℕ × ℕ × ℕ) := [(6, 22, 1, 1), (6, 23, 1, 1), (7, 18, 1, 1), (7, 22, 1, 1), (7, 23, 1, 1), (8, 9, 3, 3), (8, 19, 1, 1), (8, 20, 1, 1)]

theorem cntchunk1 : CNTP1.all cntOK = true := by decide +kernel

end CFSG.LeanEval.Ore.HeC
