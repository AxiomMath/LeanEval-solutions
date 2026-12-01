module

public import LeanEval.Ore.Sporadic.Fi23.KH.O3D

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem a3_5_0 : ((((forcedTs Fi23Tab.fast.path (Wit.cs (3 : Fin 97)) (Wit.frc (3 : Fin 97)) Fi23Tab.fast.pos 5 []).drop 0).take 4).all (Asm.clsTo (3 : Fin 97) (Asm.A (3 : Fin 97) 5) (oV3 5) 5)) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi23S
