module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C8c.Lev0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C8c.Lev1
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C8c.Lev2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C8c.Lev3
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C8c.Lev4
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C8c.Lev5

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C8c_hA : ∀ i < 6, ∀ t ∈ C8c_cfg.Ts i C8c_cfg.E.idC, C8c_cfg.E.dg t i ∈ C8c_A i ∨
    C8c_cfg.condK i C8c_cfg.E.idC t = false ∨ C8c_cfg.sub (6 - 1 - i) (i + 1) t = 0 :=
  hA_all C8c_cfg C8c_A C8c_lev_0 C8c_lev_1 C8c_lev_2 C8c_lev_3 C8c_lev_4 C8c_lev_5

end CFSG.LeanEval.Ore.Fi24S
