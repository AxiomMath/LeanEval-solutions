module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

/-- class `18h`: order 18; g'^0 = t has Fix(t) = F (0 points) -/
@[expose] def C18h_cs : List PA := [(false, 0, 141363), (false, 1, 24203), (false, 2, 10188), (false, 3, 28452), (false, 4, 130), (false, 5, 2)]
@[expose] def C18h_frc : ℕ → Option (ℕ × ℕ) := fun i => if i = 1 then some (4, 0) else if i = 2 then some (9, 0) else none
@[expose] def C18h_A : ℕ → List ℕ := fun i => if i = 0 then [0, 4076, 2, 6183, 11928, 15919, 17321, 23352, 24559, 31432, 31453, 33123, 46567, 47813, 55217, 70840, 85403, 90470, 95405, 102688, 103284, 115058, 119466, 120902, 123139, 128070, 133247, 141380, 147229, 154351, 167887, 171047, 171867, 173455, 182547, 188950, 189560, 189859, 216492, 220865, 221634, 222302, 223797, 233663, 235210, 237489, 240109, 265134, 271186, 285487, 287799, 295164, 299329, 1] else if i = 1 then [1] else if i = 2 then [2] else if i = 3 then [155485, 3] else if i = 4 then [4] else if i = 5 then [5] else []

@[expose] noncomputable def C18h_cfg : Cfg 306936 6 (List PA) := cfgC 18 1 [] C18h_frc C18h_cs

end CFSG.LeanEval.Ore.Fi24S
