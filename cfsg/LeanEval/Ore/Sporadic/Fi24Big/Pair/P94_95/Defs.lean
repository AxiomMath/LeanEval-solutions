module

public import LeanEval.Ore.Sporadic.Fi24Big.PairRed

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

/-- pair `94_95`: orders 36; path codes of `g₁'`, `g₂'`; forcing table -/
@[expose] def P94_95_cs : List PA := [(false, 0, 169533), (false, 1, 132739), (false, 2, 155069), (false, 3, 74084), (false, 4, 74), (false, 5, 0)]
@[expose] def P94_95_cs2 : List PA := [(false, 0, 56480), (false, 1, 195243), (false, 2, 208331), (false, 3, 36401), (false, 4, 95), (false, 5, 0)]
@[expose] def P94_95_xs : List (List PA) := [[(false, 0, 218311), (false, 1, 116982), (false, 2, 71910), (false, 3, 83754), (false, 4, 218), (false, 5, 1)], [(false, 0, 56480), (false, 1, 195243), (false, 2, 208331), (false, 3, 36401), (false, 4, 95), (false, 5, 0)], [(false, 0, 35501), (false, 1, 259725), (false, 2, 98322), (false, 3, 89156), (false, 4, 30), (false, 5, 1)]]
@[expose] def P94_95_frc : ℕ → Option (ℕ × ℕ) := fun i => if i = 1 then some (2, 0) else if i = 2 then some (4, 0) else none
@[expose] noncomputable def P94_95_cfg : Cfg 306936 6 (List PA) :=
  Fi24Tables.cfgF fi24_checks 36 1 [] P94_95_frc P94_95_cs P94_95_cs2

end CFSG.LeanEval.Ore.Fi24S
