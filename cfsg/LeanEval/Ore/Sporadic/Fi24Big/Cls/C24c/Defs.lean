module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

/-- class `24c`: order 24; g'^0 = t has Fix(t) = F (0 points) -/
@[expose] def C24c_cs : List PA := [(false, 0, 45515), (false, 1, 97867), (false, 2, 43084), (false, 3, 60621), (false, 4, 2), (false, 5, 0)]
@[expose] def C24c_frc : ℕ → Option (ℕ × ℕ) := fun i => if i = 1 then some (19, 0) else if i = 2 then some (12, 0) else if i = 3 then some (11, 0) else none
@[expose] def C24c_A : ℕ → List ℕ := fun i => if i = 0 then [0, 5518, 2, 6801, 8426, 8709, 9779, 11261, 15843, 17240, 20211, 36718, 41894, 44039, 49131, 50818, 59481, 61166, 65352, 70197, 76763, 77311, 80515, 82488, 86444, 86625, 87021, 91042, 99666, 100901, 108146, 110092, 114100, 116547, 119459, 121414, 126239, 127322, 129043, 134283, 139978, 146234, 150433, 153655, 155251, 156108, 156643, 161721, 163676, 166225, 167197, 167328, 168452, 189677, 199327, 209122, 215122, 217261, 3, 246404, 252899, 257395, 265698, 269478, 271358, 271628, 275652, 280587, 294636, 295950, 1, 306630] else if i = 1 then [1] else if i = 2 then [2] else if i = 3 then [3] else if i = 4 then [4] else if i = 5 then [5] else []

@[expose] noncomputable def C24c_cfg : Cfg 306936 6 (List PA) := cfgC 24 1 [] C24c_frc C24c_cs

end CFSG.LeanEval.Ore.Fi24S
