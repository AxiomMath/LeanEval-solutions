module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.Lev0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.Lev1
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.Lev2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.Lev3
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.Lev4
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.Lev5

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C18h_hA : ∀ i < 6, ∀ t ∈ C18h_cfg.Ts i C18h_cfg.E.idC, C18h_cfg.E.dg t i ∈ C18h_A i ∨
    C18h_cfg.condK i C18h_cfg.E.idC t = false ∨ C18h_cfg.sub (6 - 1 - i) (i + 1) t = 0 :=
  hA_all C18h_cfg C18h_A C18h_lev_0 C18h_lev_1 C18h_lev_2 C18h_lev_3 C18h_lev_4 C18h_lev_5

end CFSG.LeanEval.Ore.Fi24S
