module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.Lev0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.Lev1
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.Lev2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.Lev3
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.Lev4
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.Lev5

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C24d_hA : ∀ i < 6, ∀ t ∈ C24d_cfg.Ts i C24d_cfg.E.idC, C24d_cfg.E.dg t i ∈ C24d_A i ∨
    C24d_cfg.condK i C24d_cfg.E.idC t = false ∨ C24d_cfg.sub (6 - 1 - i) (i + 1) t = 0 :=
  hA_all C24d_cfg C24d_A C24d_lev_0 C24d_lev_1 C24d_lev_2 C24d_lev_3 C24d_lev_4 C24d_lev_5

end CFSG.LeanEval.Ore.Fi24S
