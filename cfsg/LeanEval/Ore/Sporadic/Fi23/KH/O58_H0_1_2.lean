module

public import LeanEval.Ore.Sporadic.Fi23.KH.O58D

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem h58_0_1_2 : ((((Asm.cfgK (58 : Fin 97)).Ts 4 ((Asm.cfgK (58 : Fin 97)).E.mc ((Asm.cfgK (58 : Fin 97)).E.mc ((Asm.cfgK (58 : Fin 97)).E.mc ((Asm.cfgK (58 : Fin 97)).E.mc [] (Asm.repT 0 145)) [(false, 1, 1539)]) [(false, 2, 10540)]) [(false, 3, 195)])).drop 630).take 315).all (fun t => (Asm.cfgK (58 : Fin 97)).subT 1 4 ((Asm.cfgK (58 : Fin 97)).E.mc ((Asm.cfgK (58 : Fin 97)).E.mc ((Asm.cfgK (58 : Fin 97)).E.mc ((Asm.cfgK (58 : Fin 97)).E.mc [] (Asm.repT 0 145)) [(false, 1, 1539)]) [(false, 2, 10540)]) [(false, 3, 195)]) t == 0) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi23S
