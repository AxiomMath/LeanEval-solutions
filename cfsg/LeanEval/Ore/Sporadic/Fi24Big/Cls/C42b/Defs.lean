module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

/-- class `42b`: order 42; g'^0 = t has Fix(t) = F (0 points) -/
@[expose] def C42b_cs : List PA := [(false, 0, 171732), (false, 1, 248924), (false, 2, 15705), (false, 3, 39171), (false, 4, 92), (false, 5, 0)]
@[expose] def C42b_frc : ℕ → Option (ℕ × ℕ) := fun i => if i = 1 then some (38, 0) else if i = 2 then some (13, 0) else if i = 3 then some (17, 0) else none
@[expose] def C42b_A : ℕ → List ℕ := fun i => if i = 0 then [0, 4949, 2, 14697, 21195, 27904, 33883, 35930, 37572, 39449, 40899, 49328, 79286, 79479, 96177, 96939, 124015, 127301, 131546, 134526, 134923, 140218, 154205, 157600, 164961, 165630, 167968, 168190, 172115, 190697, 191186, 192842, 196686, 3, 233771, 239191, 241865, 252801, 260004, 286974, 300729, 1] else if i = 1 then [1] else if i = 2 then [2] else if i = 3 then [3] else if i = 4 then [4] else if i = 5 then [5] else []

@[expose] noncomputable def C42b_cfg : Cfg 306936 6 (List PA) := cfgC 42 1 [] C42b_frc C42b_cs

end CFSG.LeanEval.Ore.Fi24S
