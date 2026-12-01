module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33b.Lev0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33b.Lev1
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33b.Lev2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33b.Lev3
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33b.Lev4
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33b.Lev5

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C33b_hA : ∀ i < 6, ∀ t ∈ C33b_cfg.Ts i C33b_cfg.E.idC, C33b_cfg.E.dg t i ∈ C33b_A i ∨
    C33b_cfg.condK i C33b_cfg.E.idC t = false ∨ C33b_cfg.sub (6 - 1 - i) (i + 1) t = 0 :=
  hA_all C33b_cfg C33b_A C33b_lev_0 C33b_lev_1 C33b_lev_2 C33b_lev_3 C33b_lev_4 C33b_lev_5

end CFSG.LeanEval.Ore.Fi24S
