module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.Lev0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.Lev1
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.Lev2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.Lev3
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.Lev4
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.Lev5

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C29a_hA : ∀ i < 6, ∀ t ∈ C29a_cfg.Ts i C29a_cfg.E.idC, C29a_cfg.E.dg t i ∈ C29a_A i ∨
    C29a_cfg.condK i C29a_cfg.E.idC t = false ∨ C29a_cfg.sub (6 - 1 - i) (i + 1) t = 0 :=
  hA_all C29a_cfg C29a_A C29a_lev_0 C29a_lev_1 C29a_lev_2 C29a_lev_3 C29a_lev_4 C29a_lev_5

end CFSG.LeanEval.Ore.Fi24S
