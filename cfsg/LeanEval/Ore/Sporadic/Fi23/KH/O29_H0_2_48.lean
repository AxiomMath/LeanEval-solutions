module

public import LeanEval.Ore.Sporadic.Fi23.KH.O29D

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem h29_0_2_48 : ((((Asm.cfgK (29 : Fin 97)).Ts 4 ((Asm.cfgK (29 : Fin 97)).E.mc ((Asm.cfgK (29 : Fin 97)).E.mc ((Asm.cfgK (29 : Fin 97)).E.mc ((Asm.cfgK (29 : Fin 97)).E.mc [] (Asm.repT 0 7446)) [(false, 1, 2187)]) [(false, 2, 11411)]) [(false, 3, 46)])).drop 1104).take 23).all (fun t => (Asm.cfgK (29 : Fin 97)).subT 1 4 ((Asm.cfgK (29 : Fin 97)).E.mc ((Asm.cfgK (29 : Fin 97)).E.mc ((Asm.cfgK (29 : Fin 97)).E.mc ((Asm.cfgK (29 : Fin 97)).E.mc [] (Asm.repT 0 7446)) [(false, 1, 2187)]) [(false, 2, 11411)]) [(false, 3, 46)]) t == 0) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi23S
