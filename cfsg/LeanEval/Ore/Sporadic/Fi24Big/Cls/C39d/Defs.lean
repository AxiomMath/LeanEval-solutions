module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

/-- class `39d`: order 39; g'^0 = t has Fix(t) = F (0 points) -/
@[expose] def C39d_cs : List PA := [(false, 0, 27091), (false, 1, 30756), (false, 2, 129668), (false, 3, 28180), (false, 4, 216), (false, 5, 1)]
@[expose] def C39d_frc : ℕ → Option (ℕ × ℕ) := fun i => if i = 1 then some (35, 0) else if i = 2 then some (36, 0) else if i = 3 then some (19, 0) else none
@[expose] def C39d_A : ℕ → List ℕ := fun i => if i = 0 then [0, 5200, 2, 12045, 17082, 28077, 34469, 38724, 42543, 53662, 69134, 76150, 78036, 91444, 98360, 105308, 110359, 123452, 124459, 125920, 134507, 139215, 145213, 147171, 149649, 183522, 197150, 207255, 217754, 3, 225709, 229944, 250496, 264206, 274160, 277944, 282612, 304955, 1] else if i = 1 then [1] else if i = 2 then [2] else if i = 3 then [3] else if i = 4 then [68856, 243331, 4] else if i = 5 then [5] else []

@[expose] noncomputable def C39d_cfg : Cfg 306936 6 (List PA) := cfgC 39 1 [] C39d_frc C39d_cs

end CFSG.LeanEval.Ore.Fi24S
