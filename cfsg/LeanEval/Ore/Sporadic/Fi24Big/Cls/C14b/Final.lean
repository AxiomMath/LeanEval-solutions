module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C14b.Lev0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C14b.Lev1
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C14b.Lev2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C14b.Lev3
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C14b.Lev4
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C14b.Lev5

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C14b_hA : ∀ i < 6, ∀ t ∈ C14b_cfg.Ts i C14b_cfg.E.idC, C14b_cfg.E.dg t i ∈ C14b_A i ∨
    C14b_cfg.condK i C14b_cfg.E.idC t = false ∨ C14b_cfg.sub (6 - 1 - i) (i + 1) t = 0 :=
  hA_all C14b_cfg C14b_A C14b_lev_0 C14b_lev_1 C14b_lev_2 C14b_lev_3 C14b_lev_4 C14b_lev_5

end CFSG.LeanEval.Ore.Fi24S
