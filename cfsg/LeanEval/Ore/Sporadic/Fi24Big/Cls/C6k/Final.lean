module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.Lev0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.Lev1
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.Lev2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.Lev3
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.Lev4
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.Lev5

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C6k_hA : ∀ i < 6, ∀ t ∈ C6k_cfg.Ts i C6k_cfg.E.idC, C6k_cfg.E.dg t i ∈ C6k_A i ∨
    C6k_cfg.condK i C6k_cfg.E.idC t = false ∨ C6k_cfg.sub (6 - 1 - i) (i + 1) t = 0 :=
  hA_all C6k_cfg C6k_A C6k_lev_0 C6k_lev_1 C6k_lev_2 C6k_lev_3 C6k_lev_4 C6k_lev_5

end CFSG.LeanEval.Ore.Fi24S
