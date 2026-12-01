module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

/-- class `27b`: order 27; g'^0 = t has Fix(t) = F (0 points) -/
@[expose] def C27b_cs : List PA := [(false, 0, 40892), (false, 1, 24398), (false, 2, 133692), (false, 3, 54746), (false, 4, 220), (false, 5, 2)]
@[expose] def C27b_frc : ℕ → Option (ℕ × ℕ) := fun i => if i = 1 then some (1, 0) else if i = 2 then some (21, 0) else if i = 3 then some (15, 0) else none
@[expose] def C27b_A : ℕ → List ℕ := fun i => if i = 0 then [0, 2, 5728, 6798, 25920, 26896, 43741, 44055, 44263, 53112, 60627, 69065, 76633, 87627, 87651, 88063, 89789, 102064, 103108, 106566, 110563, 122018, 123135, 123491, 125163, 130350, 140530, 143235, 147001, 152567, 152621, 154275, 156742, 157610, 161951, 163979, 164364, 173397, 178891, 179915, 182343, 189618, 191396, 196244, 198964, 202412, 203031, 207996, 210846, 212584, 214393, 219137, 219986, 3, 226122, 228992, 229435, 229798, 244509, 244906, 246859, 248781, 254423, 264437, 270742, 272286, 273784, 275568, 275919, 281036, 282914, 283316, 286554, 289191, 293863, 295345, 295485, 300202, 301712, 303246, 1] else if i = 1 then [1] else if i = 2 then [2] else if i = 3 then [3] else if i = 4 then [4] else if i = 5 then [5] else []

@[expose] noncomputable def C27b_cfg : Cfg 306936 6 (List PA) := cfgC 27 1 [] C27b_frc C27b_cs

end CFSG.LeanEval.Ore.Fi24S
