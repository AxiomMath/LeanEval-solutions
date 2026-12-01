module

public import LeanEval.Ore.Sporadic.Fi24Big.ClsPair

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

/-- pair P105_106: g1' = c1 rep1 c1^-1 (cs), g2' = c2 rep2 c2^-1 (cs2) -/
@[expose] def P105_106_rw1 : List ℕ := [24, 14, 9, 0, 13, 17, 20, 3]
@[expose] def P105_106_cw1 : List ℕ := [15, 10, 5, 20, 2, 11, 24, 10, 25, 4, 10, 14, 23, 17, 8, 12, 12, 17, 15, 23, 13, 16, 18, 25, 20, 25]
@[expose] def P105_106_rw2 : List ℕ := [24, 14, 9, 0, 13, 17, 20, 3, 24, 14, 9, 0, 13, 17, 20, 3]
@[expose] def P105_106_cw2 : List ℕ := [15, 10, 5, 20, 2, 11, 24, 10, 25, 4, 10, 14, 23, 17, 8, 12, 12, 17, 15, 23, 13, 16, 18, 25, 20, 25]
@[expose] def P105_106_cs : List PA := [(false, 0, 200736), (false, 1, 4633), (false, 2, 2739), (false, 3, 12483), (false, 4, 240), (false, 5, 2)]
@[expose] def P105_106_cs2 : List PA := [(false, 0, 243424), (false, 1, 30322), (false, 2, 149468), (false, 3, 87581), (false, 4, 26), (false, 5, 0)]
@[expose] def P105_106_frc : ℕ → Option (ℕ × ℕ) := fun i => if i = 1 then some (28, 0) else if i = 2 then some (27, 0) else if i = 3 then some (20, 0) else none
@[expose] noncomputable def P105_106_cfg : Cfg 306936 6 (List PA) := Fi24Tables.cfgF fi24_checks 45 1 [] P105_106_frc P105_106_cs P105_106_cs2

end CFSG.LeanEval.Ore.Fi24S
