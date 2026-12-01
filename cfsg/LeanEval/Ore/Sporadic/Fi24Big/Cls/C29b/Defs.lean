module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

/-- class `29b`: order 29; g'^0 = t has Fix(t) = F (0 points) -/
@[expose] def C29b_cs : List PA := [(false, 0, 164227), (false, 1, 70939), (false, 2, 16271), (false, 3, 50159), (false, 4, 33), (false, 5, 1)]
@[expose] def C29b_frc : ℕ → Option (ℕ × ℕ) := fun i => if i = 1 then some (22, 0) else if i = 2 then some (8, 0) else if i = 3 then some (17, 0) else none
@[expose] def C29b_A : ℕ → List ℕ := fun i => if i = 0 then [0, 2, 18584, 19653, 21803, 48369, 55348, 67542, 77202, 85282, 146754, 162925, 163104, 164016, 165872, 184129, 190959, 195217, 204398, 215558, 217395, 3, 221913, 235557, 241348, 265110, 268780, 290852, 1] else if i = 1 then [1] else if i = 2 then [2] else if i = 3 then [3] else if i = 4 then [4] else if i = 5 then [5] else []

@[expose] noncomputable def C29b_cfg : Cfg 306936 6 (List PA) := cfgC 29 1 [] C29b_frc C29b_cs

end CFSG.LeanEval.Ore.Fi24S
