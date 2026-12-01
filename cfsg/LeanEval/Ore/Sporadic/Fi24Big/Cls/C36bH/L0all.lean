module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L0grp_0

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C36bH_lv0 : (C36bH_cfg.Ts 0 C36bH_cfg.E.idC).all (okT C36bH_cfg (C36bH_A 0) 0) = true := by
  refine all_of_slices _ 3 241 _ (by decide +kernel) ?_
  intro j hj
  have : (0 ≤ j ∧ j < 3) := by omega
  rcases this with h
  · exact C36bH_lv0_g0 j (by omega) (by omega)

end CFSG.LeanEval.Ore.Fi24S
