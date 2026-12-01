module

public import LeanEval.Ore.Sporadic.Fi23.KH.O10D

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem c10_3_1 : (((oRc10 3).drop 5).take 5).all (Asm.repBool (10 : Fin 97) 3) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi23S
