module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Defs
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Cover
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Y
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H3_0_win
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H3_1_win

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C9dR_hRh3 : ∀ r ∈ C9dR_Rh 3, RepOK C9dR_cfg 3 r := by
  intro r hr
  simp only [C9dR_Rh, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · refine repOK_of_subT C9dR_cfg 3 3793 rfl ?_
    refine Cfg.subT_zero_of_cover C9dR_cfg 1 3 C9dR_cfg.E.idC (repT 3 3793) ([(0, 39), (39, 30), (69, 28), (97, 28), (125, 34), (159, 32), (191, 34), (225, 18)]) (chain_cover (by decide +kernel)) ?_
    exact C9dR_h3_0_win
  · refine repOK_of_subT C9dR_cfg 3 4071 rfl ?_
    refine Cfg.subT_zero_of_cover C9dR_cfg 1 3 C9dR_cfg.E.idC (repT 3 4071) ([(0, 35), (35, 39), (74, 32), (106, 35), (141, 44), (185, 38), (223, 20)]) (chain_cover (by decide +kernel)) ?_
    exact C9dR_h3_1_win

end CFSG.LeanEval.Ore.Fi24S
