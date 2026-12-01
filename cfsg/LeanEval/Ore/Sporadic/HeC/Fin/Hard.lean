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

theorem hard0 : (cfgP 10 11).sub 5 0 [] = 0 := by decide +kernel

theorem hard1 : (cfgP 19 20).sub 5 0 [] = 0 := by decide +kernel


end CFSG.LeanEval.Ore.HeC
