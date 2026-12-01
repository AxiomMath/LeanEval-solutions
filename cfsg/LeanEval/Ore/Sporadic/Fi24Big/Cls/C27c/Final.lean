module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.Lev0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.Lev1
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.Lev2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.Lev3
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.Lev4
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.Lev5

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C27c_hA : ∀ i < 6, ∀ t ∈ C27c_cfg.Ts i C27c_cfg.E.idC, C27c_cfg.E.dg t i ∈ C27c_A i ∨
    C27c_cfg.condK i C27c_cfg.E.idC t = false ∨ C27c_cfg.sub (6 - 1 - i) (i + 1) t = 0 :=
  hA_all C27c_cfg C27c_A C27c_lev_0 C27c_lev_1 C27c_lev_2 C27c_lev_3 C27c_lev_4 C27c_lev_5

end CFSG.LeanEval.Ore.Fi24S
