module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L3grp_0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L3grp_1
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L3grp_2

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C6k_lv3 : (C6k_cfg.Ts 3 C6k_cfg.E.idC).all (okT C6k_cfg (C6k_A 3) 3) = true := by
  refine all_of_slices _ 97 963 _ (by decide +kernel) ?_
  intro j hj
  have : (0 ≤ j ∧ j < 40) ∨ (40 ≤ j ∧ j < 80) ∨ (80 ≤ j ∧ j < 97) := by omega
  rcases this with h | h | h
  · exact C6k_lv3_g0 j (by omega) (by omega)
  · exact C6k_lv3_g1 j (by omega) (by omega)
  · exact C6k_lv3_g2 j (by omega) (by omega)

end CFSG.LeanEval.Ore.Fi24S
