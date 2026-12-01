module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

/-- class `45a`: order 45; g'^0 = t has Fix(t) = F (0 points) -/
@[expose] def C45a_cs : List PA := [(false, 0, 200736), (false, 1, 4633), (false, 2, 2739), (false, 3, 12483), (false, 4, 240), (false, 5, 2)]
@[expose] def C45a_frc : ℕ → Option (ℕ × ℕ) := fun i => if i = 1 then some (28, 0) else if i = 2 then some (27, 0) else if i = 3 then some (20, 0) else none
@[expose] def C45a_A : ℕ → List ℕ := fun i => if i = 0 then [0, 1102, 2656, 4148, 2, 6786, 37373, 39239, 39353, 45453, 53236, 54223, 57706, 73529, 87062, 92236, 107616, 109338, 117654, 119566, 120781, 123508, 123747, 126580, 138875, 139643, 147022, 148622, 158302, 161833, 180420, 191324, 215037, 3, 228692, 236284, 241918, 253146, 259772, 268242, 269092, 281088, 287316, 302496, 1] else if i = 1 then [1] else if i = 2 then [2] else if i = 3 then [3] else if i = 4 then [4] else if i = 5 then [5] else []

@[expose] noncomputable def C45a_cfg : Cfg 306936 6 (List PA) := cfgC 45 1 [] C45a_frc C45a_cs

end CFSG.LeanEval.Ore.Fi24S
