module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42b.Lev0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42b.Lev1
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42b.Lev2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42b.Lev3
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42b.Lev4
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42b.Lev5

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C42b_hA : ∀ i < 6, ∀ t ∈ C42b_cfg.Ts i C42b_cfg.E.idC, C42b_cfg.E.dg t i ∈ C42b_A i ∨
    C42b_cfg.condK i C42b_cfg.E.idC t = false ∨ C42b_cfg.sub (6 - 1 - i) (i + 1) t = 0 :=
  hA_all C42b_cfg C42b_A C42b_lev_0 C42b_lev_1 C42b_lev_2 C42b_lev_3 C42b_lev_4 C42b_lev_5

end CFSG.LeanEval.Ore.Fi24S
