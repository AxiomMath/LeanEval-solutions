module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

/-- class `21b`: order 21; g'^0 = t has Fix(t) = F (0 points) -/
@[expose] def C21b_cs : List PA := [(false, 0, 297686), (false, 1, 244661), (false, 2, 84561), (false, 3, 13458), (false, 4, 56), (false, 5, 0)]
@[expose] def C21b_frc : ℕ → Option (ℕ × ℕ) := fun i => if i = 1 then some (5, 0) else if i = 2 then some (18, 0) else if i = 3 then some (4, 0) else none
@[expose] def C21b_A : ℕ → List ℕ := fun i => if i = 0 then [0, 3829, 4484, 2, 6558, 19926, 20637, 28815, 30514, 33294, 34155, 39508, 50806, 54230, 57508, 67195, 67518, 76321, 76919, 77897, 82889, 95744, 99097, 110092, 112906, 112955, 123892, 125134, 136241, 141112, 145088, 154630, 154988, 161685, 162434, 168260, 174744, 184440, 186119, 192181, 193082, 198088, 198546, 203527, 208732, 3, 224807, 230401, 232949, 232985, 241160, 248986, 258195, 261290, 262971, 272571, 278593, 280712, 285990, 292787, 294811, 299887, 1] else if i = 1 then [1] else if i = 2 then [2] else if i = 3 then [3] else if i = 4 then [4] else if i = 5 then [5] else []

@[expose] noncomputable def C21b_cfg : Cfg 306936 6 (List PA) := cfgC 21 1 [] C21b_frc C21b_cs

end CFSG.LeanEval.Ore.Fi24S
