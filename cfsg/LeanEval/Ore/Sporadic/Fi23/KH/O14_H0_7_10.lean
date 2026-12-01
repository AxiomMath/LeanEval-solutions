module

public import LeanEval.Ore.Sporadic.Fi23.KH.O14D

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem h14_0_7_10 : ((((Asm.cfgK (14 : Fin 97)).Ts 4 ((Asm.cfgK (14 : Fin 97)).E.mc ((Asm.cfgK (14 : Fin 97)).E.mc ((Asm.cfgK (14 : Fin 97)).E.mc ((Asm.cfgK (14 : Fin 97)).E.mc [] (Asm.repT 0 584)) [(false, 1, 1175)]) [(false, 2, 11920)]) [(false, 3, 196)])).drop 1050).take 105).all (fun t => (Asm.cfgK (14 : Fin 97)).subT 1 4 ((Asm.cfgK (14 : Fin 97)).E.mc ((Asm.cfgK (14 : Fin 97)).E.mc ((Asm.cfgK (14 : Fin 97)).E.mc ((Asm.cfgK (14 : Fin 97)).E.mc [] (Asm.repT 0 584)) [(false, 1, 1175)]) [(false, 2, 11920)]) [(false, 3, 196)]) t == 0) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi23S
