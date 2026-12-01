module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

/-- class `24d`: order 24; g'^0 = t has Fix(t) = F (0 points) -/
@[expose] def C24d_cs : List PA := [(false, 0, 89065), (false, 1, 248620), (false, 2, 109600), (false, 3, 57981), (false, 4, 145), (false, 5, 0)]
@[expose] def C24d_frc : ℕ → Option (ℕ × ℕ) := fun i => if i = 1 then some (17, 0) else if i = 2 then some (4, 0) else if i = 3 then some (1, 0) else none
@[expose] def C24d_A : ℕ → List ℕ := fun i => if i = 0 then [0, 3088, 2, 8936, 20693, 22484, 24454, 25213, 27817, 33741, 35239, 38514, 42313, 46904, 59625, 62102, 72473, 72483, 77874, 79865, 85215, 88117, 95808, 102092, 106696, 109954, 110292, 114765, 119105, 119444, 122740, 123645, 125857, 132013, 135803, 135880, 137144, 139156, 139243, 139773, 140588, 145448, 152658, 173268, 174504, 179180, 182597, 187829, 192327, 204859, 208513, 217174, 217470, 3, 223913, 230991, 242071, 243041, 249342, 262872, 263342, 265394, 268310, 273601, 284714, 287715, 291428, 293760, 298076, 304420, 1, 306529] else if i = 1 then [1] else if i = 2 then [2] else if i = 3 then [3] else if i = 4 then [4] else if i = 5 then [5] else []

@[expose] noncomputable def C24d_cfg : Cfg 306936 6 (List PA) := cfgC 24 1 [] C24d_frc C24d_cs

end CFSG.LeanEval.Ore.Fi24S
