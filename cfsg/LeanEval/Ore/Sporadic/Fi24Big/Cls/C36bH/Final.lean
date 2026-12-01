module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.Lev0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.Lev1
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.Lev2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.Lev3
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.Lev4
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.Lev5

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C36bH_hA : ∀ i < 6, ∀ t ∈ C36bH_cfg.Ts i C36bH_cfg.E.idC, C36bH_cfg.E.dg t i ∈ C36bH_A i ∨
    C36bH_cfg.condK i C36bH_cfg.E.idC t = false ∨ C36bH_cfg.sub (6 - 1 - i) (i + 1) t = 0 :=
  hA_all C36bH_cfg C36bH_A C36bH_lev_0 C36bH_lev_1 C36bH_lev_2 C36bH_lev_3 C36bH_lev_4 C36bH_lev_5

end CFSG.LeanEval.Ore.Fi24S
