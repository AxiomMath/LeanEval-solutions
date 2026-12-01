module

public import LeanEval.Ore.Sporadic.Fi24Big.ClsPair

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

/-- pair P103_104: g1' = c1 rep1 c1^-1 (cs), g2' = c2 rep2 c2^-1 (cs2) -/
@[expose] def P103_104_rw1 : List ℕ := [5, 2, 25, 17, 25, 8, 1, 21]
@[expose] def P103_104_cw1 : List ℕ := [11, 15, 6, 14, 3, 4, 6, 11, 13, 13, 4, 8, 20, 23, 21, 10, 9, 15, 21, 13, 22, 14, 23, 17, 19, 25]
@[expose] def P103_104_rw2 : List ℕ := [5, 2, 25, 17, 25, 8, 1, 21, 5, 2, 25, 17, 25, 8, 1, 21, 5, 2, 25, 17, 25, 8, 1, 21, 5, 2, 25, 17, 25, 8, 1, 21, 5, 2, 25, 17, 25, 8, 1, 21, 5, 2, 25, 17, 25, 8, 1, 21, 5, 2, 25, 17, 25, 8, 1, 21, 5, 2, 25, 17, 25, 8, 1, 21, 5, 2, 25, 17, 25, 8, 1, 21, 5, 2, 25, 17, 25, 8, 1, 21, 5, 2, 25, 17, 25, 8, 1, 21]
@[expose] def P103_104_cw2 : List ℕ := [11, 15, 6, 14, 3, 4, 6, 11, 13, 13, 4, 8, 20, 23, 21, 10, 9, 15, 21, 13, 22, 14, 23, 17, 19, 25]
@[expose] def P103_104_cs : List PA := [(false, 0, 171732), (false, 1, 248924), (false, 2, 15705), (false, 3, 39171), (false, 4, 92), (false, 5, 0)]
@[expose] def P103_104_cs2 : List PA := [(false, 0, 67028), (false, 1, 102177), (false, 2, 71094), (false, 3, 61537), (false, 4, 15), (false, 5, 1)]
@[expose] def P103_104_frc : ℕ → Option (ℕ × ℕ) := fun i => if i = 1 then some (38, 0) else if i = 2 then some (13, 0) else if i = 3 then some (17, 0) else none
@[expose] noncomputable def P103_104_cfg : Cfg 306936 6 (List PA) := Fi24Tables.cfgF fi24_checks 42 1 [] P103_104_frc P103_104_cs P103_104_cs2

end CFSG.LeanEval.Ore.Fi24S
