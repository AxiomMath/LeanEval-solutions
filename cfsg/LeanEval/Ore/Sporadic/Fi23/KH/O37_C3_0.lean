module

public import LeanEval.Ore.Sporadic.Fi23.KH.O37D

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem c37_3_0 : (((oRc37 3).drop 0).take 3).all (Asm.repBool (37 : Fin 97) 3) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi23S
