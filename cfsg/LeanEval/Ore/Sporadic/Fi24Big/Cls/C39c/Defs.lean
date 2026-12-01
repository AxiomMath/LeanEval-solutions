module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

/-- class `39c`: order 39; g'^0 = t has Fix(t) = F (0 points) -/
@[expose] def C39c_cs : List PA := [(false, 0, 171456), (false, 1, 22796), (false, 2, 171417), (false, 3, 52060), (false, 4, 164), (false, 5, 2)]
@[expose] def C39c_frc : ℕ → Option (ℕ × ℕ) := fun i => if i = 1 then some (35, 0) else if i = 2 then some (36, 0) else if i = 3 then some (17, 0) else none
@[expose] def C39c_A : ℕ → List ℕ := fun i => if i = 0 then [0, 3340, 2, 9166, 9295, 20355, 27330, 27433, 38485, 43615, 45041, 46738, 58704, 64732, 65116, 67298, 101326, 114816, 123542, 125429, 132429, 152273, 155590, 162826, 179411, 185144, 186501, 189353, 192190, 193192, 198484, 201757, 202381, 3, 253561, 269658, 269699, 302963, 1] else if i = 1 then [1] else if i = 2 then [2] else if i = 3 then [3] else if i = 4 then [47678, 223463, 4] else if i = 5 then [5] else []

@[expose] noncomputable def C39c_cfg : Cfg 306936 6 (List PA) := cfgC 39 1 [] C39c_frc C39c_cs

end CFSG.LeanEval.Ore.Fi24S
