module

public import LeanEval.Ore.Sporadic.Fi24Big.ClsPair

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

/-- pair P100_101: g1' = c1 rep1 c1^-1 (cs), g2' = c2 rep2 c2^-1 (cs2) -/
@[expose] def P100_101_rw1 : List ℕ := [0, 12, 25, 23, 16, 25, 4, 16]
@[expose] def P100_101_cw1 : List ℕ := [17, 19, 3, 15, 3, 4, 16, 12, 15, 24, 7, 13, 15, 13, 9, 9, 13, 16, 19, 23, 15, 15, 18, 25, 22, 20]
@[expose] def P100_101_rw2 : List ℕ := [0, 12, 25, 23, 16, 25, 4, 16, 0, 12, 25, 23, 16, 25, 4, 16]
@[expose] def P100_101_cw2 : List ℕ := [17, 19, 3, 15, 3, 4, 16, 12, 15, 24, 7, 13, 15, 13, 9, 9, 13, 16, 19, 23, 15, 15, 18, 25, 22, 20]
@[expose] def P100_101_cs : List PA := [(false, 0, 171456), (false, 1, 22796), (false, 2, 171417), (false, 3, 52060), (false, 4, 164), (false, 5, 2)]
@[expose] def P100_101_cs2 : List PA := [(false, 0, 193537), (false, 1, 176504), (false, 2, 17068), (false, 3, 39655), (false, 4, 44), (false, 5, 1)]
@[expose] def P100_101_frc : ℕ → Option (ℕ × ℕ) := fun i => if i = 1 then some (35, 0) else if i = 2 then some (36, 0) else if i = 3 then some (17, 0) else none
@[expose] noncomputable def P100_101_cfg : Cfg 306936 6 (List PA) := Fi24Tables.cfgF fi24_checks 39 1 [] P100_101_frc P100_101_cs P100_101_cs2

end CFSG.LeanEval.Ore.Fi24S
