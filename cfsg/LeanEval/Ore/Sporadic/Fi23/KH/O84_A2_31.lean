module

public import LeanEval.Ore.Sporadic.Fi23.KH.O84D

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem a84_2_31 : ((((forcedTs Fi23Tab.fast.path (Wit.cs (84 : Fin 97)) (Wit.frc (84 : Fin 97)) Fi23Tab.fast.pos 2 []).drop 24769).take 575).all (Asm.clsTo (84 : Fin 97) (Asm.A (84 : Fin 97) 2) (oV84 2) 2)) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi23S
