module

public import LeanEval.Ore.Sporadic.Fi23.KH.O78D

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem c78_0_0 : (((oRc78 0).drop 0).take 1).all (Asm.repBool (78 : Fin 97) 0) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi23S
