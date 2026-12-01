module

public import LeanEval.Ore.Sporadic.Fi23.KH.O92D

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem c92_4_3 : (((oRc92 4).drop 103).take 12).all (Asm.repBool (92 : Fin 97) 4) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi23S
