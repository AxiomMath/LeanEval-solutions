module

public import LeanEval.Ore.Sporadic.Fi23.KH.O78D

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem a78_2_26 : ((((forcedTs Fi23Tab.fast.path (Wit.cs (78 : Fin 97)) (Wit.frc (78 : Fin 97)) Fi23Tab.fast.pos 2 []).drop 20774).take 799).all (Asm.clsTo (78 : Fin 97) (Asm.A (78 : Fin 97) 2) (oV78 2) 2)) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi23S
