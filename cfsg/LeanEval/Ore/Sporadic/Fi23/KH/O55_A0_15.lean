module

public import LeanEval.Ore.Sporadic.Fi23.KH.O55D

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem a55_0_15 : ((((forcedTs Fi23Tab.fast.path (Wit.cs (55 : Fin 97)) (Wit.frc (55 : Fin 97)) Fi23Tab.fast.pos 0 []).drop 29985).take 1686).all (Asm.clsTo (55 : Fin 97) (Asm.A (55 : Fin 97) 0) (oV55 0) 0)) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi23S
