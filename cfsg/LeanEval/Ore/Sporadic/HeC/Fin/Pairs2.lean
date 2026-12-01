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

@[expose] def CNTP2 : List (ℕ × ℕ × ℕ × ℕ) := [(9, 19, 1, 1), (9, 20, 1, 1), (14, 15, 1, 3), (14, 24, 1, 1), (14, 25, 1, 1), (15, 24, 1, 1), (15, 25, 1, 1), (16, 17, 1, 3)]

theorem cntchunk2 : CNTP2.all cntOK = true := by decide +kernel

end CFSG.LeanEval.Ore.HeC
