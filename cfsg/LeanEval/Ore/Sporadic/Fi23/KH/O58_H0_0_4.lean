module

public import LeanEval.Ore.Sporadic.Fi23.KH.O58D

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem h58_0_0_4 : ((((Asm.cfgK (58 : Fin 97)).Ts 4 ((Asm.cfgK (58 : Fin 97)).E.mc ((Asm.cfgK (58 : Fin 97)).E.mc ((Asm.cfgK (58 : Fin 97)).E.mc ((Asm.cfgK (58 : Fin 97)).E.mc [] (Asm.repT 0 192)) [(false, 1, 1503)]) [(false, 2, 22591)]) [(false, 3, 147)])).drop 1008).take 252).all (fun t => (Asm.cfgK (58 : Fin 97)).subT 1 4 ((Asm.cfgK (58 : Fin 97)).E.mc ((Asm.cfgK (58 : Fin 97)).E.mc ((Asm.cfgK (58 : Fin 97)).E.mc ((Asm.cfgK (58 : Fin 97)).E.mc [] (Asm.repT 0 192)) [(false, 1, 1503)]) [(false, 2, 22591)]) [(false, 3, 147)]) t == 0) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi23S
