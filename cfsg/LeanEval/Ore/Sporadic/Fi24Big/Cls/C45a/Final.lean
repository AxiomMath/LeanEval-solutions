module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45a.Lev0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45a.Lev1
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45a.Lev2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45a.Lev3
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45a.Lev4
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45a.Lev5

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C45a_hA : ∀ i < 6, ∀ t ∈ C45a_cfg.Ts i C45a_cfg.E.idC, C45a_cfg.E.dg t i ∈ C45a_A i ∨
    C45a_cfg.condK i C45a_cfg.E.idC t = false ∨ C45a_cfg.sub (6 - 1 - i) (i + 1) t = 0 :=
  hA_all C45a_cfg C45a_A C45a_lev_0 C45a_lev_1 C45a_lev_2 C45a_lev_3 C45a_lev_4 C45a_lev_5

end CFSG.LeanEval.Ore.Fi24S
