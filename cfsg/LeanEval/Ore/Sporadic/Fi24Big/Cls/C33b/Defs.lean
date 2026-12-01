module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

/-- class `33b`: order 33; g'^0 = t has Fix(t) = F (0 points) -/
@[expose] def C33b_cs : List PA := [(false, 0, 58258), (false, 1, 168782), (false, 2, 208390), (false, 3, 15618), (false, 4, 64), (false, 5, 2)]
@[expose] def C33b_frc : ℕ → Option (ℕ × ℕ) := fun i => if i = 1 then some (12, 0) else if i = 2 then some (23, 0) else if i = 3 then some (26, 0) else none
@[expose] def C33b_A : ℕ → List ℕ := fun i => if i = 0 then [0, 2047, 2, 7345, 7823, 9215, 26232, 30722, 31216, 44152, 46530, 47505, 50847, 55243, 73111, 102924, 125359, 134474, 163228, 164612, 175068, 189901, 194215, 203272, 3, 228366, 232340, 257898, 263429, 269041, 278738, 288886, 1] else if i = 1 then [1] else if i = 2 then [2] else if i = 3 then [3] else if i = 4 then [4] else if i = 5 then [5] else []

@[expose] noncomputable def C33b_cfg : Cfg 306936 6 (List PA) := cfgC 33 1 [] C33b_frc C33b_cs

end CFSG.LeanEval.Ore.Fi24S
