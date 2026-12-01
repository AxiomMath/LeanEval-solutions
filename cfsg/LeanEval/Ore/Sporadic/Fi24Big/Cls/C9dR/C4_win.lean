module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.C4_grp0

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C9dR_c4_win : ∀ p ∈ ([(0, 26), (26, 21)]), (((C9dR_Rc 4).drop p.1).take p.2).all (repBool C9dR_cfg 4) = true :=
  C9dR_c4_g0

end CFSG.LeanEval.Ore.Fi24S
