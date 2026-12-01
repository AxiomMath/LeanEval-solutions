module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.Lev0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.Lev1
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.Lev2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.Lev3
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.Lev4
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.Lev5

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C24c_hA : ∀ i < 6, ∀ t ∈ C24c_cfg.Ts i C24c_cfg.E.idC, C24c_cfg.E.dg t i ∈ C24c_A i ∨
    C24c_cfg.condK i C24c_cfg.E.idC t = false ∨ C24c_cfg.sub (6 - 1 - i) (i + 1) t = 0 :=
  hA_all C24c_cfg C24c_A C24c_lev_0 C24c_lev_1 C24c_lev_2 C24c_lev_3 C24c_lev_4 C24c_lev_5

end CFSG.LeanEval.Ore.Fi24S
