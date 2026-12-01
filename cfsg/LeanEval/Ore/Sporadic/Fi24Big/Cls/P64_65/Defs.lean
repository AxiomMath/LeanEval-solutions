module

public import LeanEval.Ore.Sporadic.Fi24Big.ClsPair

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

/-- pair P64_65: g1' = c1 rep1 c1^-1 (cs), g2' = c2 rep2 c2^-1 (cs2) -/
@[expose] def P64_65_rw1 : List ℕ := [24, 14, 15, 20, 12, 25, 6, 3]
@[expose] def P64_65_cw1 : List ℕ := [4, 2, 11, 20, 3, 10, 13, 21, 9, 5, 10, 13, 13, 17, 8, 11, 15, 18, 14, 13, 18, 15, 17, 19, 21, 25]
@[expose] def P64_65_rw2 : List ℕ := [24, 14, 15, 20, 12, 25, 6, 3, 24, 14, 15, 20, 12, 25, 6, 3, 24, 14, 15, 20, 12, 25, 6, 3, 24, 14, 15, 20, 12, 25, 6, 3, 24, 14, 15, 20, 12, 25, 6, 3]
@[expose] def P64_65_cw2 : List ℕ := [4, 2, 11, 20, 3, 10, 13, 21, 9, 5, 10, 13, 13, 17, 8, 11, 15, 18, 14, 13, 18, 15, 17, 19, 21, 25]
@[expose] def P64_65_cs : List PA := [(false, 0, 12377), (false, 1, 136167), (false, 2, 168783), (false, 3, 64049), (false, 4, 84), (false, 5, 0)]
@[expose] def P64_65_cs2 : List PA := [(false, 0, 161602), (false, 1, 98190), (false, 2, 35683), (false, 3, 65973), (false, 4, 10), (false, 5, 2)]
@[expose] def P64_65_frc : ℕ → Option (ℕ × ℕ) := fun i => if i = 1 then some (2, 0) else if i = 2 then some (4, 0) else if i = 3 then some (16, 0) else none
@[expose] noncomputable def P64_65_cfg : Cfg 306936 6 (List PA) := Fi24Tables.cfgF fi24_checks 18 1 [] P64_65_frc P64_65_cs P64_65_cs2

end CFSG.LeanEval.Ore.Fi24S
