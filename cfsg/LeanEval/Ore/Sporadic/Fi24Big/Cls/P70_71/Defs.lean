module

public import LeanEval.Ore.Sporadic.Fi24Big.ClsPair

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

/-- pair P70_71: g1' = c1 rep1 c1^-1 (cs), g2' = c2 rep2 c2^-1 (cs2) -/
@[expose] def P70_71_rw1 : List ℕ := [6, 16, 6, 7, 10, 8, 2, 2]
@[expose] def P70_71_cw1 : List ℕ := [22, 18, 10, 4, 3, 7, 12, 15, 22, 5, 11, 19, 22, 21, 10, 12, 18, 14, 14, 23, 14, 12, 19, 21, 23, 25]
@[expose] def P70_71_rw2 : List ℕ := [6, 16, 6, 7, 10, 8, 2, 2, 6, 16, 6, 7, 10, 8, 2, 2]
@[expose] def P70_71_cw2 : List ℕ := [22, 18, 10, 4, 3, 7, 12, 15, 22, 5, 11, 19, 22, 21, 10, 12, 18, 14, 14, 23, 14, 12, 19, 21, 23, 25]
@[expose] def P70_71_cs : List PA := [(false, 0, 241329), (false, 1, 26381), (false, 2, 28945), (false, 3, 78142), (false, 4, 235), (false, 5, 0)]
@[expose] def P70_71_cs2 : List PA := [(false, 0, 283517), (false, 1, 115126), (false, 2, 24072), (false, 3, 42739), (false, 4, 216), (false, 5, 1)]
@[expose] def P70_71_frc : ℕ → Option (ℕ × ℕ) := fun i => if i = 1 then some (17, 0) else if i = 2 then some (2, 0) else if i = 3 then some (19, 0) else none
@[expose] noncomputable def P70_71_cfg : Cfg 306936 6 (List PA) := Fi24Tables.cfgF fi24_checks 21 1 [] P70_71_frc P70_71_cs P70_71_cs2

end CFSG.LeanEval.Ore.Fi24S
