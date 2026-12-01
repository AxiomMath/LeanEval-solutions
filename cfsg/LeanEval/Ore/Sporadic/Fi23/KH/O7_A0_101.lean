module

public import LeanEval.Ore.Sporadic.Fi23.KH.O7D

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem a7_0_101 : ((((forcedTs Fi23Tab.fast.path (Wit.cs (7 : Fin 97)) (Wit.frc (7 : Fin 97)) Fi23Tab.fast.pos 0 []).drop 30199).take 299).all (Asm.clsTo (7 : Fin 97) (Asm.A (7 : Fin 97) 0) (oV7 0) 0)) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi23S
