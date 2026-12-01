module

public import LeanEval.Ore.Sporadic.Fi24Big.ClsPair

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

/-- pair P77_78: g1' = c1 rep1 c1^-1 (cs), g2' = c2 rep2 c2^-1 (cs2) -/
@[expose] def P77_78_rw1 : List ℕ := [19, 0, 25, 7, 20, 5, 17, 18]
@[expose] def P77_78_cw1 : List ℕ := [24, 23, 2, 12, 0, 21, 22, 15, 6, 9, 23, 11, 23, 11, 9, 24, 14, 13, 18, 14, 24, 19, 25]
@[expose] def P77_78_rw2 : List ℕ := [1, 9, 24, 21]
@[expose] def P77_78_cw2 : List ℕ := [24, 23, 2, 12, 0, 21, 22, 15, 6, 9, 23, 11, 23, 11, 9, 24, 14, 13, 18, 14, 24, 19, 25]
@[expose] def P77_78_cs : List PA := [(false, 0, 45515), (false, 1, 97867), (false, 2, 43084), (false, 3, 60621), (false, 4, 2), (false, 5, 0)]
@[expose] def P77_78_cs2 : List PA := [(false, 0, 286191), (false, 1, 254198), (false, 2, 180193), (false, 3, 79376), (false, 4, 73), (false, 5, 0)]
@[expose] def P77_78_frc : ℕ → Option (ℕ × ℕ) := fun i => if i = 1 then some (19, 0) else if i = 2 then some (12, 0) else if i = 3 then some (11, 0) else none
@[expose] noncomputable def P77_78_cfg : Cfg 306936 6 (List PA) := Fi24Tables.cfgF fi24_checks 24 1 [] P77_78_frc P77_78_cs P77_78_cs2

end CFSG.LeanEval.Ore.Fi24S
