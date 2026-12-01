module

public import LeanEval.Ore.Sporadic.Fi23.KH.O65D

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem oY_bool65 : ((List.range 6).all fun i => (oY65 i).all fun y => Asm.chkY (Wit.cs (65 : Fin 97)) y i) = true := by
  decide +kernel

theorem oF_bool65 : ((List.range 6).all fun i => forestGo 31671 (oY65 i).length
    (fun j v => Fi23Tab.fast.path.ev ((oY65 i).getD j []) v) (oR65 i) (oF65 i)) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi23S
