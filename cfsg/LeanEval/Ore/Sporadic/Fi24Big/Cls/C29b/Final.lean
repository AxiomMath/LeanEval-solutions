module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.Lev0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.Lev1
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.Lev2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.Lev3
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.Lev4
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.Lev5

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C29b_hA : ∀ i < 6, ∀ t ∈ C29b_cfg.Ts i C29b_cfg.E.idC, C29b_cfg.E.dg t i ∈ C29b_A i ∨
    C29b_cfg.condK i C29b_cfg.E.idC t = false ∨ C29b_cfg.sub (6 - 1 - i) (i + 1) t = 0 :=
  hA_all C29b_cfg C29b_A C29b_lev_0 C29b_lev_1 C29b_lev_2 C29b_lev_3 C29b_lev_4 C29b_lev_5

end CFSG.LeanEval.Ore.Fi24S
