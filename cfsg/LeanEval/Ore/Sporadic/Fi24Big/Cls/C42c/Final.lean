module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42c.Lev0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42c.Lev1
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42c.Lev2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42c.Lev3
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42c.Lev4
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42c.Lev5

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C42c_hA : ∀ i < 6, ∀ t ∈ C42c_cfg.Ts i C42c_cfg.E.idC, C42c_cfg.E.dg t i ∈ C42c_A i ∨
    C42c_cfg.condK i C42c_cfg.E.idC t = false ∨ C42c_cfg.sub (6 - 1 - i) (i + 1) t = 0 :=
  hA_all C42c_cfg C42c_A C42c_lev_0 C42c_lev_1 C42c_lev_2 C42c_lev_3 C42c_lev_4 C42c_lev_5

end CFSG.LeanEval.Ore.Fi24S
