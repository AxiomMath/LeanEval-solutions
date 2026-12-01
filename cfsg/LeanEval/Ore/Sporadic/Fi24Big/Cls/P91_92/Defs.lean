module

public import LeanEval.Ore.Sporadic.Fi24Big.ClsPair

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

/-- pair P91_92: g1' = c1 rep1 c1^-1 (cs), g2' = c2 rep2 c2^-1 (cs2) -/
@[expose] def P91_92_rw1 : List ℕ := [18, 15, 16, 12, 18, 1, 15, 7]
@[expose] def P91_92_cw1 : List ℕ := [11, 23, 9, 2, 17, 14, 10, 16, 5, 12, 12, 11, 23, 11, 12, 21, 18, 14, 14, 13, 21, 23, 19, 25]
@[expose] def P91_92_rw2 : List ℕ := [18, 15, 16, 12, 18, 1, 15, 7, 18, 15, 16, 12, 18, 1, 15, 7, 18, 15, 16, 12, 18, 1, 15, 7, 18, 15, 16, 12, 18, 1, 15, 7, 18, 15, 16, 12, 18, 1, 15, 7]
@[expose] def P91_92_cw2 : List ℕ := [11, 23, 9, 2, 17, 14, 10, 16, 5, 12, 12, 11, 23, 11, 12, 21, 18, 14, 14, 13, 21, 23, 19, 25]
@[expose] def P91_92_cs : List PA := [(false, 0, 134225), (false, 1, 195160), (false, 2, 103199), (false, 3, 88496), (false, 4, 213), (false, 5, 1)]
@[expose] def P91_92_cs2 : List PA := [(false, 0, 39102), (false, 1, 59418), (false, 2, 153629), (false, 3, 68562), (false, 4, 96), (false, 5, 0)]
@[expose] def P91_92_frc : ℕ → Option (ℕ × ℕ) := fun i => if i = 1 then some (23, 0) else if i = 2 then some (18, 0) else none
@[expose] noncomputable def P91_92_cfg : Cfg 306936 6 (List PA) := Fi24Tables.cfgF fi24_checks 33 1 [] P91_92_frc P91_92_cs P91_92_cs2

end CFSG.LeanEval.Ore.Fi24S
