module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45b.Lev0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45b.Lev1
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45b.Lev2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45b.Lev3
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45b.Lev4
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45b.Lev5

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C45b_hA : ∀ i < 6, ∀ t ∈ C45b_cfg.Ts i C45b_cfg.E.idC, C45b_cfg.E.dg t i ∈ C45b_A i ∨
    C45b_cfg.condK i C45b_cfg.E.idC t = false ∨ C45b_cfg.sub (6 - 1 - i) (i + 1) t = 0 :=
  hA_all C45b_cfg C45b_A C45b_lev_0 C45b_lev_1 C45b_lev_2 C45b_lev_3 C45b_lev_4 C45b_lev_5

end CFSG.LeanEval.Ore.Fi24S
