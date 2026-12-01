module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

/-- class `24g`: order 24; g'^0 = t has Fix(t) = F (0 points) -/
@[expose] def C24g_cs : List PA := [(false, 0, 31735), (false, 1, 234610), (false, 2, 163616), (false, 3, 51316), (false, 4, 8), (false, 5, 1)]
@[expose] def C24g_frc : ℕ → Option (ℕ × ℕ) := fun i => if i = 1 then some (16, 0) else if i = 2 then some (19, 0) else if i = 3 then some (11, 0) else none
@[expose] def C24g_A : ℕ → List ℕ := fun i => if i = 0 then [0, 3982, 5112, 2, 25316, 26918, 30538, 31186, 36766, 43922, 57176, 63919, 65551, 65893, 69560, 70498, 83669, 86685, 92480, 94015, 103274, 112540, 123008, 124740, 131070, 131789, 138910, 179260, 179582, 181214, 183275, 184010, 191011, 194503, 212502, 3, 222987, 229727, 235577, 243759, 261882, 264254, 266388, 267977, 268239, 284966, 298275, 1] else if i = 1 then [1] else if i = 2 then [2] else if i = 3 then [3] else if i = 4 then [4] else if i = 5 then [5] else []

@[expose] noncomputable def C24g_cfg : Cfg 306936 6 (List PA) := cfgC 24 1 [] C24g_frc C24g_cs

end CFSG.LeanEval.Ore.Fi24S
