module

public import LeanEval.Ore.Sporadic.Fi23.KH.O65D

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem a65_0_104 : ((((forcedTs Fi23Tab.fast.path (Wit.cs (65 : Fin 97)) (Wit.frc (65 : Fin 97)) Fi23Tab.fast.pos 0 []).drop 31096).take 299).all (Asm.clsTo (65 : Fin 97) (Asm.A (65 : Fin 97) 0) (oV65 0) 0)) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi23S
