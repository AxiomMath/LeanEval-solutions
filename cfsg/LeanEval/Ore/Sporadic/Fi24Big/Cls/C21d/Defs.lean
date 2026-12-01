module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

/-- class `21d`: order 21; g'^0 = t has Fix(t) = F (0 points) -/
@[expose] def C21d_cs : List PA := [(false, 0, 135052), (false, 1, 270714), (false, 2, 206228), (false, 3, 40209), (false, 4, 103), (false, 5, 0)]
@[expose] def C21d_frc : ℕ → Option (ℕ × ℕ) := fun i => if i = 1 then some (18, 0) else if i = 2 then some (19, 0) else if i = 3 then some (20, 0) else none
@[expose] def C21d_A : ℕ → List ℕ := fun i => if i = 0 then [0, 2, 6702, 6771, 15472, 37724, 49435, 59651, 64799, 88693, 94236, 114799, 116682, 125946, 134012, 137041, 141608, 148526, 152965, 153352, 162867, 172564, 196839, 201470, 215907, 217168, 3, 227894, 228957, 241848, 253297, 254911, 258330, 262086, 264294, 277077, 286287, 293045, 296850, 298305, 300958, 1] else if i = 1 then [1] else if i = 2 then [2] else if i = 3 then [3] else if i = 4 then [4] else if i = 5 then [5] else []

@[expose] noncomputable def C21d_cfg : Cfg 306936 6 (List PA) := cfgC 21 1 [] C21d_frc C21d_cs

end CFSG.LeanEval.Ore.Fi24S
