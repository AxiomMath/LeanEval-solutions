module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

/-- class `33a`: order 33; g'^0 = t has Fix(t) = F (0 points) -/
@[expose] def C33a_cs : List PA := [(false, 0, 123553), (false, 1, 224460), (false, 2, 126850), (false, 3, 88419), (false, 4, 158), (false, 5, 0)]
@[expose] def C33a_frc : ℕ → Option (ℕ × ℕ) := fun i => if i = 1 then some (14, 0) else if i = 2 then some (7, 0) else if i = 3 then some (18, 0) else none
@[expose] def C33a_A : ℕ → List ℕ := fun i => if i = 0 then [0, 2, 10060, 18726, 22342, 25972, 53073, 64454, 72345, 75013, 92160, 94750, 97128, 103968, 112951, 114617, 117775, 126544, 137972, 152803, 161813, 184462, 193760, 3, 224140, 225413, 244095, 250775, 262908, 276248, 292154, 297759, 1] else if i = 1 then [1] else if i = 2 then [2] else if i = 3 then [3] else if i = 4 then [4] else if i = 5 then [5] else []

@[expose] noncomputable def C33a_cfg : Cfg 306936 6 (List PA) := cfgC 33 1 [] C33a_frc C33a_cs

end CFSG.LeanEval.Ore.Fi24S
