module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

/-- class `27c`: order 27; g'^0 = t has Fix(t) = F (0 points) -/
@[expose] def C27c_cs : List PA := [(false, 0, 157477), (false, 1, 62899), (false, 2, 73338), (false, 3, 75686), (false, 4, 154), (false, 5, 1)]
@[expose] def C27c_frc : ℕ → Option (ℕ × ℕ) := fun i => if i = 1 then some (9, 0) else if i = 2 then some (7, 0) else if i = 3 then some (2, 0) else none
@[expose] def C27c_A : ℕ → List ℕ := fun i => if i = 0 then [0, 2, 7146, 7333, 7842, 10373, 11157, 19498, 24606, 32221, 39795, 42577, 47332, 47887, 53559, 54934, 55344, 55575, 59893, 62755, 66091, 67247, 73618, 86390, 92820, 97009, 99630, 100995, 101381, 101748, 103723, 106872, 107982, 109189, 116640, 122899, 135407, 136884, 142710, 145615, 149624, 150134, 154575, 156172, 161025, 162007, 168645, 171534, 175932, 176374, 181505, 189291, 195962, 201436, 210409, 211443, 211728, 216293, 220080, 3, 221936, 222631, 225298, 226582, 245406, 253217, 255030, 255801, 256981, 258537, 261395, 268961, 269214, 269475, 280532, 283433, 283523, 283593, 295153, 299459, 1] else if i = 1 then [1] else if i = 2 then [2] else if i = 3 then [3] else if i = 4 then [4] else if i = 5 then [5] else []

@[expose] noncomputable def C27c_cfg : Cfg 306936 6 (List PA) := cfgC 27 1 [] C27c_frc C27c_cs

end CFSG.LeanEval.Ore.Fi24S
