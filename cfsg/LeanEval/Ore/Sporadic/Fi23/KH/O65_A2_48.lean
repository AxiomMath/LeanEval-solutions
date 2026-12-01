module

public import LeanEval.Ore.Sporadic.Fi23.KH.O65D

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem a65_2_48 : ((((forcedTs Fi23Tab.fast.path (Wit.cs (65 : Fin 97)) (Wit.frc (65 : Fin 97)) Fi23Tab.fast.pos 2 []).drop 14352).take 299).all (Asm.clsTo (65 : Fin 97) (Asm.A (65 : Fin 97) 2) (oV65 2) 2)) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi23S
