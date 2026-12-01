module

public import LeanEval.Ore.Sporadic.Fi24Big.ClsPair

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

/-- pair P84_85: g1' = c1 rep1 c1^-1 (cs), g2' = c2 rep2 c2^-1 (cs2) -/
@[expose] def P84_85_rw1 : List ℕ := [4, 14, 8, 15, 5, 14, 16, 1]
@[expose] def P84_85_cw1 : List ℕ := [11, 2, 12, 25, 0, 5, 23, 4, 13, 5, 9, 12, 24, 14, 11, 12, 21, 18, 15, 16, 14, 14, 24, 18, 24]
@[expose] def P84_85_rw2 : List ℕ := [8, 13, 16, 1, 15, 0, 14]
@[expose] def P84_85_cw2 : List ℕ := [11, 2, 12, 25, 0, 5, 23, 4, 13, 5, 9, 12, 24, 14, 11, 12, 21, 18, 15, 16, 14, 14, 24, 18, 24]
@[expose] def P84_85_cs : List PA := [(false, 0, 40892), (false, 1, 24398), (false, 2, 133692), (false, 3, 54746), (false, 4, 220), (false, 5, 2)]
@[expose] def P84_85_cs2 : List PA := [(false, 0, 170541), (false, 1, 224459), (false, 2, 41823), (false, 3, 56043), (false, 4, 84), (false, 5, 2)]
@[expose] def P84_85_frc : ℕ → Option (ℕ × ℕ) := fun i => if i = 1 then some (1, 0) else if i = 2 then some (21, 0) else if i = 3 then some (15, 0) else none
@[expose] noncomputable def P84_85_cfg : Cfg 306936 6 (List PA) := Fi24Tables.cfgF fi24_checks 27 1 [] P84_85_frc P84_85_cs P84_85_cs2

end CFSG.LeanEval.Ore.Fi24S
