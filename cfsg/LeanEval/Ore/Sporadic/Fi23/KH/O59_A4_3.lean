module

public import LeanEval.Ore.Sporadic.Fi23.KH.O59D

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem a59_4_3 : ((((forcedTs Fi23Tab.fast.path (Wit.cs (59 : Fin 97)) (Wit.frc (59 : Fin 97)) Fi23Tab.fast.pos 4 []).drop 1026).take 234).all (Asm.clsTo (59 : Fin 97) (Asm.A (59 : Fin 97) 4) (oV59 4) 4)) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi23S
