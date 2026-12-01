module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36aH.L3grp_0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36aH.L3grp_1
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36aH.L3grp_2

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000

theorem C36aH_lv3 : (C36aH_cfg.Ts 3 C36aH_cfg.E.idC).all (okT C36aH_cfg (C36aH_A 3) 3) = true := by
  refine all_of_slices _ 101 933 _ (by decide +kernel) ?_
  intro j hj
  have : (0 ≤ j ∧ j < 40) ∨ (40 ≤ j ∧ j < 80) ∨ (80 ≤ j ∧ j < 101) := by omega
  rcases this with h | h | h
  · exact C36aH_lv3_g0 j (by omega) (by omega)
  · exact C36aH_lv3_g1 j (by omega) (by omega)
  · exact C36aH_lv3_g2 j (by omega) (by omega)

end CFSG.LeanEval.Ore.Fi24S
