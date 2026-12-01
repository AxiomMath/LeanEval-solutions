module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C20b.Lev0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C20b.Lev1
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C20b.Lev2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C20b.Lev3
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C20b.Lev4
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C20b.Lev5

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C20b_hA : ∀ i < 6, ∀ t ∈ C20b_cfg.Ts i C20b_cfg.E.idC, C20b_cfg.E.dg t i ∈ C20b_A i ∨
    C20b_cfg.condK i C20b_cfg.E.idC t = false ∨ C20b_cfg.sub (6 - 1 - i) (i + 1) t = 0 :=
  hA_all C20b_cfg C20b_A C20b_lev_0 C20b_lev_1 C20b_lev_2 C20b_lev_3 C20b_lev_4 C20b_lev_5

end CFSG.LeanEval.Ore.Fi24S
