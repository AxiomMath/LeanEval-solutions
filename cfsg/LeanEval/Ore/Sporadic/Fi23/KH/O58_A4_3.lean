module

public import LeanEval.Ore.Sporadic.Fi23.KH.O58D

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem a58_4_3 : ((((forcedTs Fi23Tab.fast.path (Wit.cs (58 : Fin 97)) (Wit.frc (58 : Fin 97)) Fi23Tab.fast.pos 4 []).drop 1026).take 234).all (Asm.clsTo (58 : Fin 97) (Asm.A (58 : Fin 97) 4) (oV58 4) 4)) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi23S
