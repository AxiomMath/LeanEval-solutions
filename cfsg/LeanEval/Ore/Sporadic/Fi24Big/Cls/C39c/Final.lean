module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.Lev0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.Lev1
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.Lev2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.Lev3
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.Lev4
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.Lev5

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C39c_hA : ∀ i < 6, ∀ t ∈ C39c_cfg.Ts i C39c_cfg.E.idC, C39c_cfg.E.dg t i ∈ C39c_A i ∨
    C39c_cfg.condK i C39c_cfg.E.idC t = false ∨ C39c_cfg.sub (6 - 1 - i) (i + 1) t = 0 :=
  hA_all C39c_cfg C39c_A C39c_lev_0 C39c_lev_1 C39c_lev_2 C39c_lev_3 C39c_lev_4 C39c_lev_5

end CFSG.LeanEval.Ore.Fi24S
