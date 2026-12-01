module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21c.Lev0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21c.Lev1
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21c.Lev2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21c.Lev3
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21c.Lev4
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21c.Lev5

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C21c_hA : ∀ i < 6, ∀ t ∈ C21c_cfg.Ts i C21c_cfg.E.idC, C21c_cfg.E.dg t i ∈ C21c_A i ∨
    C21c_cfg.condK i C21c_cfg.E.idC t = false ∨ C21c_cfg.sub (6 - 1 - i) (i + 1) t = 0 :=
  hA_all C21c_cfg C21c_A C21c_lev_0 C21c_lev_1 C21c_lev_2 C21c_lev_3 C21c_lev_4 C21c_lev_5

end CFSG.LeanEval.Ore.Fi24S
