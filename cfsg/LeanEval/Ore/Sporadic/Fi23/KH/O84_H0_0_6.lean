module

public import LeanEval.Ore.Sporadic.Fi23.KH.O84D

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem h84_0_0_6 : ((((Asm.cfgK (84 : Fin 97)).Ts 4 ((Asm.cfgK (84 : Fin 97)).E.mc ((Asm.cfgK (84 : Fin 97)).E.mc ((Asm.cfgK (84 : Fin 97)).E.mc ((Asm.cfgK (84 : Fin 97)).E.mc [] (Asm.repT 0 151)) [(false, 1, 669)]) [(false, 2, 619)]) [(false, 3, 214)])).drop 1080).take 180).all (fun t => (Asm.cfgK (84 : Fin 97)).subT 1 4 ((Asm.cfgK (84 : Fin 97)).E.mc ((Asm.cfgK (84 : Fin 97)).E.mc ((Asm.cfgK (84 : Fin 97)).E.mc ((Asm.cfgK (84 : Fin 97)).E.mc [] (Asm.repT 0 151)) [(false, 1, 669)]) [(false, 2, 619)]) [(false, 3, 214)]) t == 0) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi23S
