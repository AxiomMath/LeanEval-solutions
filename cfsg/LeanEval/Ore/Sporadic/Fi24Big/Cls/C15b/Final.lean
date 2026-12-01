module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.Lev0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.Lev1
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.Lev2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.Lev3
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.Lev4
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.Lev5

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C15b_hA : ∀ i < 6, ∀ t ∈ C15b_cfg.Ts i C15b_cfg.E.idC, C15b_cfg.E.dg t i ∈ C15b_A i ∨
    C15b_cfg.condK i C15b_cfg.E.idC t = false ∨ C15b_cfg.sub (6 - 1 - i) (i + 1) t = 0 :=
  hA_all C15b_cfg C15b_A C15b_lev_0 C15b_lev_1 C15b_lev_2 C15b_lev_3 C15b_lev_4 C15b_lev_5

end CFSG.LeanEval.Ore.Fi24S
