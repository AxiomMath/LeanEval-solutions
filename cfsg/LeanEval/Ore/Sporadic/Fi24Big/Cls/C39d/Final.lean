module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.Lev0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.Lev1
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.Lev2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.Lev3
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.Lev4
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.Lev5

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C39d_hA : ∀ i < 6, ∀ t ∈ C39d_cfg.Ts i C39d_cfg.E.idC, C39d_cfg.E.dg t i ∈ C39d_A i ∨
    C39d_cfg.condK i C39d_cfg.E.idC t = false ∨ C39d_cfg.sub (6 - 1 - i) (i + 1) t = 0 :=
  hA_all C39d_cfg C39d_A C39d_lev_0 C39d_lev_1 C39d_lev_2 C39d_lev_3 C39d_lev_4 C39d_lev_5

end CFSG.LeanEval.Ore.Fi24S
