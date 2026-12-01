module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

/-- class `21c`: order 21; g'^0 = t has Fix(t) = F (0 points) -/
@[expose] def C21c_cs : List PA := [(false, 0, 241329), (false, 1, 26381), (false, 2, 28945), (false, 3, 78142), (false, 4, 235), (false, 5, 0)]
@[expose] def C21c_frc : ℕ → Option (ℕ × ℕ) := fun i => if i = 1 then some (17, 0) else if i = 2 then some (2, 0) else if i = 3 then some (19, 0) else none
@[expose] def C21c_A : ℕ → List ℕ := fun i => if i = 0 then [0, 395, 5046, 2, 6702, 14624, 19591, 23773, 25678, 27723, 27740, 28382, 31615, 33595, 40460, 46488, 63250, 74141, 76298, 79735, 80287, 80487, 89739, 97207, 97411, 110045, 139011, 150144, 164140, 177404, 177456, 187987, 207745, 3, 231380, 233788, 253723, 254989, 266366, 270339, 288135, 1] else if i = 1 then [1] else if i = 2 then [2] else if i = 3 then [3] else if i = 4 then [4] else if i = 5 then [5] else []

@[expose] noncomputable def C21c_cfg : Cfg 306936 6 (List PA) := cfgC 21 1 [] C21c_frc C21c_cs

end CFSG.LeanEval.Ore.Fi24S
