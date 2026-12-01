module

public import LeanEval.Ore.Sporadic.Fi23.KH.O10D

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem h10_0_0_36 : ((((Asm.cfgK (10 : Fin 97)).Ts 3 ((Asm.cfgK (10 : Fin 97)).E.mc ((Asm.cfgK (10 : Fin 97)).E.mc ((Asm.cfgK (10 : Fin 97)).E.mc [] (Asm.repT 0 4)) [(false, 1, 1353)]) [(false, 2, 13965)])).drop 232).take 8).all (fun t => (Asm.cfgK (10 : Fin 97)).subT 2 3 ((Asm.cfgK (10 : Fin 97)).E.mc ((Asm.cfgK (10 : Fin 97)).E.mc ((Asm.cfgK (10 : Fin 97)).E.mc [] (Asm.repT 0 4)) [(false, 1, 1353)]) [(false, 2, 13965)]) t == 0) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi23S
