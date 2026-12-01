module

public import LeanEval.Ore.Sporadic.Fi23.KH.O64D

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem h64_0_0_0 : ((((Asm.cfgK (64 : Fin 97)).Ts 4 ((Asm.cfgK (64 : Fin 97)).E.mc ((Asm.cfgK (64 : Fin 97)).E.mc ((Asm.cfgK (64 : Fin 97)).E.mc ((Asm.cfgK (64 : Fin 97)).E.mc [] (Asm.repT 0 27)) [(false, 1, 3375)]) [(false, 2, 2732)]) [(false, 3, 214)])).drop 0).take 1260).all (fun t => (Asm.cfgK (64 : Fin 97)).subT 1 4 ((Asm.cfgK (64 : Fin 97)).E.mc ((Asm.cfgK (64 : Fin 97)).E.mc ((Asm.cfgK (64 : Fin 97)).E.mc ((Asm.cfgK (64 : Fin 97)).E.mc [] (Asm.repT 0 27)) [(false, 1, 3375)]) [(false, 2, 2732)]) [(false, 3, 214)]) t == 0) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi23S
