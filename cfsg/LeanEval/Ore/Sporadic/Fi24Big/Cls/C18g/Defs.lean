module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

/-- class `18g`: order 18; g'^0 = t has Fix(t) = F (0 points) -/
@[expose] def C18g_cs : List PA := [(false, 0, 12377), (false, 1, 136167), (false, 2, 168783), (false, 3, 64049), (false, 4, 84), (false, 5, 0)]
@[expose] def C18g_frc : ℕ → Option (ℕ × ℕ) := fun i => if i = 1 then some (2, 0) else if i = 2 then some (4, 0) else if i = 3 then some (16, 0) else none
@[expose] def C18g_A : ℕ → List ℕ := fun i => if i = 0 then [0, 925, 3463, 2, 12076, 17396, 20290, 22264, 29905, 37993, 39454, 50343, 52155, 53106, 58768, 60176, 61616, 62489, 67911, 78215, 79811, 83648, 84462, 84980, 87241, 89232, 93006, 96586, 99333, 101701, 103237, 103357, 105002, 108123, 108239, 109073, 111453, 113306, 127639, 130787, 132059, 134411, 138377, 139562, 139752, 142722, 149686, 154179, 159339, 160681, 160770, 165083, 165615, 169957, 170306, 173688, 177472, 181325, 184520, 185457, 186203, 189763, 190155, 192200, 195801, 197651, 197719, 201695, 204745, 209059, 209961, 213326, 214799, 218242, 3, 224746, 225567, 226028, 226860, 229750, 231924, 232937, 233254, 234460, 236679, 237392, 241493, 247918, 249152, 251130, 254908, 258007, 266301, 266604, 272823, 274901, 276663, 280651, 287439, 288016, 289523, 295214, 296650, 299708, 300063, 302228, 304416, 1] else if i = 1 then [1] else if i = 2 then [2] else if i = 3 then [3] else if i = 4 then [4] else if i = 5 then [5] else []

@[expose] noncomputable def C18g_cfg : Cfg 306936 6 (List PA) := cfgC 18 1 [] C18g_frc C18g_cs

end CFSG.LeanEval.Ore.Fi24S
