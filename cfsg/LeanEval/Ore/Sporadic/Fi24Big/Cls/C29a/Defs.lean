module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

/-- class `29a`: order 29; g'^0 = t has Fix(t) = F (0 points) -/
@[expose] def C29a_cs : List PA := [(false, 0, 40892), (false, 1, 191677), (false, 2, 1377), (false, 3, 71971), (false, 4, 160), (false, 5, 2)]
@[expose] def C29a_frc : ℕ → Option (ℕ × ℕ) := fun i => if i = 1 then some (1, 0) else if i = 2 then some (14, 0) else if i = 3 then some (19, 0) else none
@[expose] def C29a_A : ℕ → List ℕ := fun i => if i = 0 then [0, 2, 11857, 17532, 46371, 50761, 67916, 74587, 79683, 126313, 139965, 156500, 178486, 182655, 184649, 184865, 202509, 3, 227021, 231599, 247014, 261705, 277396, 277772, 277967, 289847, 293085, 299216, 1] else if i = 1 then [1] else if i = 2 then [2] else if i = 3 then [3] else if i = 4 then [4] else if i = 5 then [5] else []

@[expose] noncomputable def C29a_cfg : Cfg 306936 6 (List PA) := cfgC 29 1 [] C29a_frc C29a_cs

end CFSG.LeanEval.Ore.Fi24S
