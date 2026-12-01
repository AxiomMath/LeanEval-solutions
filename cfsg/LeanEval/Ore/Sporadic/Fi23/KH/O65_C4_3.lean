module

public import LeanEval.Ore.Sporadic.Fi23.KH.O65D

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem c65_4_3 : (((oRc65 4).drop 3).take 1).all (Asm.repBool (65 : Fin 97) 4) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi23S
