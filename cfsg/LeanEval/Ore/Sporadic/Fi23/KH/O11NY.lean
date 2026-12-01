module

public import LeanEval.Ore.Sporadic.Fi23.KH.O11N
public import LeanEval.Ore.Sporadic.Fi23.AData

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem n11Y_bool : ((List.range 6).all fun i => (n11Y i).all fun y => Asm.chkY n11Cs y i) = true := by
  decide +kernel

theorem n11F_bool : ((List.range 6).all fun i => forestGo 31671 (n11Y i).length
    (fun j v => Fi23Tab.fast.path.ev ((n11Y i).getD j []) v) (n11R i) (n11F i)) = true := by
  decide +kernel

/-- the dead representatives of the levels `≥ 1` (cheap) -/
theorem n11Rb : ((List.range 6).all fun i => (n11R i).all fun r =>
    i == 0 || Asm.repBoolC n11Ord n11Frc n11Cs i r) = true := by
  decide +kernel

theorem n11A_prod : Nprod n11A 0 6 ≤ Nprod (Asm.A (11 : Fin 97)) 0 6 := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi23S
