module

public import LeanEval.Ore.Sporadic.Fi23.KH.O34D

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem h34_0_2_0 : ((((Asm.cfgK (34 : Fin 97)).Ts 4 ((Asm.cfgK (34 : Fin 97)).E.mc ((Asm.cfgK (34 : Fin 97)).E.mc ((Asm.cfgK (34 : Fin 97)).E.mc ((Asm.cfgK (34 : Fin 97)).E.mc [] (Asm.repT 0 398)) [(false, 1, 1013)]) [(false, 2, 11269)]) [(false, 3, 176)])).drop 0).take 1260).all (fun t => (Asm.cfgK (34 : Fin 97)).subT 1 4 ((Asm.cfgK (34 : Fin 97)).E.mc ((Asm.cfgK (34 : Fin 97)).E.mc ((Asm.cfgK (34 : Fin 97)).E.mc ((Asm.cfgK (34 : Fin 97)).E.mc [] (Asm.repT 0 398)) [(false, 1, 1013)]) [(false, 2, 11269)]) [(false, 3, 176)]) t == 0) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi23S
