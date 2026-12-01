module

public import LeanEval.Ore.Sporadic.Fi23.KH.O10D

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem a10_0_12 : ((((forcedTs Fi23Tab.fast.path (Wit.cs (10 : Fin 97)) (Wit.frc (10 : Fin 97)) Fi23Tab.fast.pos 0 []).drop 23988).take 1999).all (Asm.clsTo (10 : Fin 97) (Asm.A (10 : Fin 97) 0) (oV10 0) 0)) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi23S
