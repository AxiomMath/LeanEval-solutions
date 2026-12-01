module

public import LeanEval.Ore.Sporadic.Fi23.KH.O47D

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem oY_bool47 : ((List.range 6).all fun i => (oY47 i).all fun y => Asm.chkY (Wit.cs (47 : Fin 97)) y i) = true := by
  decide +kernel

theorem oF_bool47 : ((List.range 6).all fun i => forestGo 31671 (oY47 i).length
    (fun j v => Fi23Tab.fast.path.ev ((oY47 i).getD j []) v) (oR47 i) (oF47 i)) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi23S
