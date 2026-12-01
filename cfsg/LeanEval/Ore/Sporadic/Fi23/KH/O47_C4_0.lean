module

public import LeanEval.Ore.Sporadic.Fi23.KH.O47D

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem c47_4_0 : (((oRc47 4).drop 0).take 18).all (Asm.repBool (47 : Fin 97) 4) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi23S
