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

@[expose] def CNTP3 : List (ℕ × ℕ × ℕ × ℕ) := [(18, 22, 1, 1), (18, 23, 1, 1), (22, 23, 1, 3), (24, 25, 1, 3), (27, 30, 1, 0)]

theorem cntchunk3 : CNTP3.all cntOK = true := by decide +kernel

end CFSG.LeanEval.Ore.HeC
