module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12i.L0grp_0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12i.L0grp_1
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12i.L0grp_2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12i.L0grp_3
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12i.L0grp_4
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12i.L0grp_5
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12i.L0grp_6
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12i.L0grp_7

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C12i_lv0 : (C12i_cfg.Ts 0 C12i_cfg.E.idC).all (okT C12i_cfg (C12i_A 0) 0) = true := by
  refine all_of_slices _ 305 1009 _ (by decide +kernel) ?_
  intro j hj
  have : (0 ≤ j ∧ j < 40) ∨ (40 ≤ j ∧ j < 80) ∨ (80 ≤ j ∧ j < 120) ∨ (120 ≤ j ∧ j < 160) ∨ (160 ≤ j ∧ j < 200) ∨ (200 ≤ j ∧ j < 240) ∨ (240 ≤ j ∧ j < 280) ∨ (280 ≤ j ∧ j < 305) := by omega
  rcases this with h | h | h | h | h | h | h | h
  · exact C12i_lv0_g0 j (by omega) (by omega)
  · exact C12i_lv0_g1 j (by omega) (by omega)
  · exact C12i_lv0_g2 j (by omega) (by omega)
  · exact C12i_lv0_g3 j (by omega) (by omega)
  · exact C12i_lv0_g4 j (by omega) (by omega)
  · exact C12i_lv0_g5 j (by omega) (by omega)
  · exact C12i_lv0_g6 j (by omega) (by omega)
  · exact C12i_lv0_g7 j (by omega) (by omega)

end CFSG.LeanEval.Ore.Fi24S
