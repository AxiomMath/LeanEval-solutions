module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

/-- class `42c`: order 42; g'^0 = t has Fix(t) = F (0 points) -/
@[expose] def C42c_cs : List PA := [(false, 0, 89065), (false, 1, 246742), (false, 2, 131949), (false, 3, 75932), (false, 4, 64), (false, 5, 0)]
@[expose] def C42c_frc : ℕ → Option (ℕ × ℕ) := fun i => if i = 1 then some (37, 0) else if i = 2 then some (20, 0) else if i = 3 then some (1, 0) else none
@[expose] def C42c_A : ℕ → List ℕ := fun i => if i = 0 then [0, 2, 22700, 33575, 52069, 64454, 78472, 84549, 93202, 95412, 95561, 95963, 105010, 105065, 105638, 107793, 122448, 138471, 155252, 156988, 162413, 175683, 183341, 198818, 201555, 214829, 217720, 219061, 3, 224049, 227767, 230113, 235404, 251048, 257389, 262818, 266358, 271073, 295004, 298933, 300670, 1] else if i = 1 then [1] else if i = 2 then [2] else if i = 3 then [3] else if i = 4 then [4] else if i = 5 then [5] else []

@[expose] noncomputable def C42c_cfg : Cfg 306936 6 (List PA) := cfgC 42 1 [] C42c_frc C42c_cs

end CFSG.LeanEval.Ore.Fi24S
