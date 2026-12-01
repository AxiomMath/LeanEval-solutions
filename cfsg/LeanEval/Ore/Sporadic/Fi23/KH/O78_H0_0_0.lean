module

public import LeanEval.Ore.Sporadic.Fi23.KH.O78D

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem h78_0_0_0 : ((((Asm.cfgK (78 : Fin 97)).Ts 4 ((Asm.cfgK (78 : Fin 97)).E.mc ((Asm.cfgK (78 : Fin 97)).E.mc ((Asm.cfgK (78 : Fin 97)).E.mc ((Asm.cfgK (78 : Fin 97)).E.mc [] (Asm.repT 0 177)) [(false, 1, 2420)]) [(false, 2, 3684)]) [(false, 3, 85)])).drop 0).take 1260).all (fun t => (Asm.cfgK (78 : Fin 97)).subT 1 4 ((Asm.cfgK (78 : Fin 97)).E.mc ((Asm.cfgK (78 : Fin 97)).E.mc ((Asm.cfgK (78 : Fin 97)).E.mc ((Asm.cfgK (78 : Fin 97)).E.mc [] (Asm.repT 0 177)) [(false, 1, 2420)]) [(false, 2, 3684)]) [(false, 3, 85)]) t == 0) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi23S
