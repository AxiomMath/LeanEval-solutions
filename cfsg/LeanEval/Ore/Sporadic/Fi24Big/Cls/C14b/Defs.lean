module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

/-- class `14b`: order 14; g'^0 = t has Fix(t) = F (0 points) -/
@[expose] def C14b_cs : List PA := [(false, 0, 8968), (false, 1, 90962), (false, 2, 148907), (false, 3, 25274), (false, 4, 192), (false, 5, 1)]
@[expose] def C14b_frc : ℕ → Option (ℕ × ℕ) := fun i => if i = 1 then some (3, 0) else if i = 2 then some (11, 0) else if i = 3 then some (6, 0) else none
@[expose] def C14b_A : ℕ → List ℕ := fun i => if i = 0 then [0, 2, 6527, 8259, 15318, 18037, 22062, 24646, 31751, 31950, 36601, 41876, 66977, 67465, 67955, 86415, 86916, 91784, 109749, 116605, 125740, 130154, 147398, 160921, 162981, 168994, 181559, 186603, 187787, 218496, 220042, 3, 240550, 245730, 257781, 258366, 262478, 290039, 290894, 293086, 296955, 1] else if i = 1 then [1] else if i = 2 then [2] else if i = 3 then [3] else if i = 4 then [4] else if i = 5 then [5] else []

@[expose] noncomputable def C14b_cfg : Cfg 306936 6 (List PA) := cfgC 14 1 [] C14b_frc C14b_cs

end CFSG.LeanEval.Ore.Fi24S
