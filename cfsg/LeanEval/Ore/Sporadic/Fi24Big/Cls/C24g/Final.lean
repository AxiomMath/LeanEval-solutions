module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24g.Lev0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24g.Lev1
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24g.Lev2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24g.Lev3
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24g.Lev4
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24g.Lev5

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C24g_hA : ∀ i < 6, ∀ t ∈ C24g_cfg.Ts i C24g_cfg.E.idC, C24g_cfg.E.dg t i ∈ C24g_A i ∨
    C24g_cfg.condK i C24g_cfg.E.idC t = false ∨ C24g_cfg.sub (6 - 1 - i) (i + 1) t = 0 :=
  hA_all C24g_cfg C24g_A C24g_lev_0 C24g_lev_1 C24g_lev_2 C24g_lev_3 C24g_lev_4 C24g_lev_5

end CFSG.LeanEval.Ore.Fi24S
