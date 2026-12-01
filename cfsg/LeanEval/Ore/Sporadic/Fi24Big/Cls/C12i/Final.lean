module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12i.Lev0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12i.Lev1
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12i.Lev2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12i.Lev3
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12i.Lev4
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12i.Lev5

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C12i_hA : ∀ i < 6, ∀ t ∈ C12i_cfg.Ts i C12i_cfg.E.idC, C12i_cfg.E.dg t i ∈ C12i_A i ∨
    C12i_cfg.condK i C12i_cfg.E.idC t = false ∨ C12i_cfg.sub (6 - 1 - i) (i + 1) t = 0 :=
  hA_all C12i_cfg C12i_A C12i_lev_0 C12i_lev_1 C12i_lev_2 C12i_lev_3 C12i_lev_4 C12i_lev_5

end CFSG.LeanEval.Ore.Fi24S
