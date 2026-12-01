module

public import LeanEval.Ore.Sporadic.Fi23.KH.O65D

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem h65_0_5_37 : ((((Asm.cfgK (65 : Fin 97)).Ts 3 ((Asm.cfgK (65 : Fin 97)).E.mc ((Asm.cfgK (65 : Fin 97)).E.mc ((Asm.cfgK (65 : Fin 97)).E.mc [] (Asm.repT 0 1922)) [(false, 1, 1523)]) [(false, 2, 7948)])).drop 148).take 4).all (fun t => (Asm.cfgK (65 : Fin 97)).subT 2 3 ((Asm.cfgK (65 : Fin 97)).E.mc ((Asm.cfgK (65 : Fin 97)).E.mc ((Asm.cfgK (65 : Fin 97)).E.mc [] (Asm.repT 0 1922)) [(false, 1, 1523)]) [(false, 2, 7948)]) t == 0) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi23S
