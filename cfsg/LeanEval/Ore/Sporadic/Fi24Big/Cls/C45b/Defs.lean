module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

/-- class `45b`: order 45; g'^0 = t has Fix(t) = F (0 points) -/
@[expose] def C45b_cs : List PA := [(false, 0, 202352), (false, 1, 150336), (false, 2, 200431), (false, 3, 14151), (false, 4, 198), (false, 5, 1)]
@[expose] def C45b_frc : ℕ → Option (ℕ × ℕ) := fun i => if i = 1 then some (27, 0) else if i = 2 then some (40, 0) else if i = 3 then some (31, 0) else none
@[expose] def C45b_A : ℕ → List ℕ := fun i => if i = 0 then [0, 2, 6551, 11198, 32281, 41220, 52022, 52739, 54287, 59287, 60004, 68525, 69253, 72084, 100374, 103166, 104982, 113267, 117121, 124294, 141802, 143463, 146000, 146980, 179454, 181021, 192474, 194342, 199608, 200711, 209418, 210063, 210880, 3, 227881, 235411, 246017, 251418, 276451, 278192, 278611, 289820, 303311, 303925, 1] else if i = 1 then [1] else if i = 2 then [2] else if i = 3 then [3] else if i = 4 then [4] else if i = 5 then [5] else []

@[expose] noncomputable def C45b_cfg : Cfg 306936 6 (List PA) := cfgC 45 1 [] C45b_frc C45b_cs

end CFSG.LeanEval.Ore.Fi24S
