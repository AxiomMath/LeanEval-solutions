module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21d.Lev0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21d.Lev1
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21d.Lev2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21d.Lev3
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21d.Lev4
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21d.Lev5

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C21d_hA : ∀ i < 6, ∀ t ∈ C21d_cfg.Ts i C21d_cfg.E.idC, C21d_cfg.E.dg t i ∈ C21d_A i ∨
    C21d_cfg.condK i C21d_cfg.E.idC t = false ∨ C21d_cfg.sub (6 - 1 - i) (i + 1) t = 0 :=
  hA_all C21d_cfg C21d_A C21d_lev_0 C21d_lev_1 C21d_lev_2 C21d_lev_3 C21d_lev_4 C21d_lev_5

end CFSG.LeanEval.Ore.Fi24S
