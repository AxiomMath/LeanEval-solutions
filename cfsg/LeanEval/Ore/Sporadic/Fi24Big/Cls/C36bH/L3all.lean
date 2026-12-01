module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3grp_0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3grp_1
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3grp_2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3grp_3
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3grp_4
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3grp_5
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3grp_6

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C36bH_lv3 : (C36bH_cfg.Ts 3 C36bH_cfg.E.idC).all (okT C36bH_cfg (C36bH_A 3) 3) = true := by
  refine all_of_slices _ 269 347 _ (by decide +kernel) ?_
  intro j hj
  have : (0 ≤ j ∧ j < 40) ∨ (40 ≤ j ∧ j < 80) ∨ (80 ≤ j ∧ j < 120) ∨ (120 ≤ j ∧ j < 160) ∨ (160 ≤ j ∧ j < 200) ∨ (200 ≤ j ∧ j < 240) ∨ (240 ≤ j ∧ j < 269) := by omega
  rcases this with h | h | h | h | h | h | h
  · exact C36bH_lv3_g0 j (by omega) (by omega)
  · exact C36bH_lv3_g1 j (by omega) (by omega)
  · exact C36bH_lv3_g2 j (by omega) (by omega)
  · exact C36bH_lv3_g3 j (by omega) (by omega)
  · exact C36bH_lv3_g4 j (by omega) (by omega)
  · exact C36bH_lv3_g5 j (by omega) (by omega)
  · exact C36bH_lv3_g6 j (by omega) (by omega)

end CFSG.LeanEval.Ore.Fi24S
