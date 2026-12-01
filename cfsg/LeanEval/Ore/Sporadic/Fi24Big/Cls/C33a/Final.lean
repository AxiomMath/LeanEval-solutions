module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.Lev0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.Lev1
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.Lev2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.Lev3
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.Lev4
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.Lev5

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C33a_hA : ∀ i < 6, ∀ t ∈ C33a_cfg.Ts i C33a_cfg.E.idC, C33a_cfg.E.dg t i ∈ C33a_A i ∨
    C33a_cfg.condK i C33a_cfg.E.idC t = false ∨ C33a_cfg.sub (6 - 1 - i) (i + 1) t = 0 :=
  hA_all C33a_cfg C33a_A C33a_lev_0 C33a_lev_1 C33a_lev_2 C33a_lev_3 C33a_lev_4 C33a_lev_5

end CFSG.LeanEval.Ore.Fi24S
