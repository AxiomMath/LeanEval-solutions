module

public import LeanEval.Ore.Sporadic.Fi23.KH.O92D

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem h92_0_4_1 : ((((Asm.cfgK (92 : Fin 97)).Ts 4 ((Asm.cfgK (92 : Fin 97)).E.mc ((Asm.cfgK (92 : Fin 97)).E.mc ((Asm.cfgK (92 : Fin 97)).E.mc ((Asm.cfgK (92 : Fin 97)).E.mc [] (Asm.repT 0 187)) [(false, 1, 2559)]) [(false, 2, 16598)]) [(false, 3, 283)])).drop 630).take 630).all (fun t => (Asm.cfgK (92 : Fin 97)).subT 1 4 ((Asm.cfgK (92 : Fin 97)).E.mc ((Asm.cfgK (92 : Fin 97)).E.mc ((Asm.cfgK (92 : Fin 97)).E.mc ((Asm.cfgK (92 : Fin 97)).E.mc [] (Asm.repT 0 187)) [(false, 1, 2559)]) [(false, 2, 16598)]) [(false, 3, 283)]) t == 0) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi23S
