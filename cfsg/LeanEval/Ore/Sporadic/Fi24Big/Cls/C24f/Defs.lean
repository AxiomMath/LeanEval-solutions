module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

/-- class `24f`: order 24; g'^0 = t has Fix(t) = F (0 points) -/
@[expose] def C24f_cs : List PA := [(false, 0, 118095), (false, 1, 264744), (false, 2, 135043), (false, 3, 5514), (false, 4, 126), (false, 5, 2)]
@[expose] def C24f_frc : ℕ → Option (ℕ × ℕ) := fun i => if i = 1 then some (17, 0) else if i = 2 then some (12, 0) else if i = 3 then some (5, 0) else none
@[expose] def C24f_A : ℕ → List ℕ := fun i => if i = 0 then [0, 3480, 2, 9533, 12237, 44824, 47342, 48184, 63450, 72023, 74791, 80015, 87490, 92189, 92648, 99104, 99642, 105993, 111150, 124171, 125397, 134237, 139234, 144267, 149362, 156620, 159050, 174223, 176915, 182356, 191841, 204791, 204868, 3, 223646, 237265, 244654, 251182, 254121, 256958, 257772, 269857, 277494, 277696, 290614, 292603, 302363, 1] else if i = 1 then [1] else if i = 2 then [2] else if i = 3 then [3] else if i = 4 then [4] else if i = 5 then [5] else []

@[expose] noncomputable def C24f_cfg : Cfg 306936 6 (List PA) := cfgC 24 1 [] C24f_frc C24f_cs

end CFSG.LeanEval.Ore.Fi24S
