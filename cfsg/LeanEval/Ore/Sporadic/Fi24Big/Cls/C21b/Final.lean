module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21b.Lev0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21b.Lev1
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21b.Lev2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21b.Lev3
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21b.Lev4
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21b.Lev5

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C21b_hA : ∀ i < 6, ∀ t ∈ C21b_cfg.Ts i C21b_cfg.E.idC, C21b_cfg.E.dg t i ∈ C21b_A i ∨
    C21b_cfg.condK i C21b_cfg.E.idC t = false ∨ C21b_cfg.sub (6 - 1 - i) (i + 1) t = 0 :=
  hA_all C21b_cfg C21b_A C21b_lev_0 C21b_lev_1 C21b_lev_2 C21b_lev_3 C21b_lev_4 C21b_lev_5

end CFSG.LeanEval.Ore.Fi24S
