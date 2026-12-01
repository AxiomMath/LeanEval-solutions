module

public import Mathlib.Tactic.IntervalCases
public import LeanEval.Ore.Sporadic.Fi23.KCover
public import LeanEval.Ore.Sporadic.Fi23.AData

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem k72_0_47 : ((((Asm.cfgK (72 : Fin 97)).Ts 0 (Asm.cfgK (72 : Fin 97)).E.idC).drop 27166).take 578).all ((Asm.cfgK (72 : Fin 97)).clsT (Asm.A (72 : Fin 97)) 0) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi23S
