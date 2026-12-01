module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H3_0_grp0

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C9dR_h3_0_win : ∀ p ∈ ([(0, 39), (39, 30), (69, 28), (97, 28), (125, 34), (159, 32), (191, 34), (225, 18)]), (((C9dR_cfg.Ts 4 (C9dR_cfg.E.mc C9dR_cfg.E.idC (repT 3 3793))).drop p.1).take p.2).all ((fun t => C9dR_cfg.subT 1 4 (C9dR_cfg.E.mc C9dR_cfg.E.idC (repT 3 3793)) t == 0)) = true :=
  C9dR_h3_0_g0

end CFSG.LeanEval.Ore.Fi24S
