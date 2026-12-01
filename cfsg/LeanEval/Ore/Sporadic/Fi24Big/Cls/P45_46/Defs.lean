module

public import LeanEval.Ore.Sporadic.Fi24Big.ClsPair

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

/-- pair P45_46: g1' = c1 rep1 c1^-1 (cs), g2' = c2 rep2 c2^-1 (cs2) -/
@[expose] def P45_46_rw1 : List ℕ := [21, 3, 12, 17, 11, 21, 17, 15]
@[expose] def P45_46_cw1 : List ℕ := [7, 2, 4, 15, 2, 4, 7, 10, 17, 4, 8, 15, 22, 13, 9, 11, 19, 12, 18, 25, 15, 23, 25]
@[expose] def P45_46_rw2 : List ℕ := [18, 21, 25, 11, 16, 17, 6, 13, 2, 18, 8, 18]
@[expose] def P45_46_cw2 : List ℕ := [7, 2, 4, 15, 2, 4, 7, 10, 17, 4, 8, 15, 22, 13, 9, 11, 19, 12, 18, 25, 15, 23, 25]
@[expose] def P45_46_cs : List PA := [(false, 0, 140002), (false, 1, 226164), (false, 2, 46425), (false, 3, 84081), (false, 4, 91), (false, 5, 2)]
@[expose] def P45_46_cs2 : List PA := [(false, 0, 252589), (false, 1, 246077), (false, 2, 137435), (false, 3, 13375), (false, 4, 158), (false, 5, 2)]
@[expose] def P45_46_frc : ℕ → Option (ℕ × ℕ) := fun i => if i = 1 then some (6, 0) else if i = 2 then some (2, 0) else if i = 3 then some (10, 0) else none
@[expose] noncomputable def P45_46_cfg : Cfg 306936 6 (List PA) := Fi24Tables.cfgF fi24_checks 12 1 [] P45_46_frc P45_46_cs P45_46_cs2

end CFSG.LeanEval.Ore.Fi24S
