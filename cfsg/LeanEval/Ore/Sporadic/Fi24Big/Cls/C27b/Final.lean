module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27b.Lev0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27b.Lev1
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27b.Lev2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27b.Lev3
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27b.Lev4
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27b.Lev5

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C27b_hA : ∀ i < 6, ∀ t ∈ C27b_cfg.Ts i C27b_cfg.E.idC, C27b_cfg.E.dg t i ∈ C27b_A i ∨
    C27b_cfg.condK i C27b_cfg.E.idC t = false ∨ C27b_cfg.sub (6 - 1 - i) (i + 1) t = 0 :=
  hA_all C27b_cfg C27b_A C27b_lev_0 C27b_lev_1 C27b_lev_2 C27b_lev_3 C27b_lev_4 C27b_lev_5

end CFSG.LeanEval.Ore.Fi24S
