module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.Lev0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.Lev1
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.Lev2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.Lev3
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.Lev4
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.Lev5

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C12j_hA : ∀ i < 6, ∀ t ∈ C12j_cfg.Ts i C12j_cfg.E.idC, C12j_cfg.E.dg t i ∈ C12j_A i ∨
    C12j_cfg.condK i C12j_cfg.E.idC t = false ∨ C12j_cfg.sub (6 - 1 - i) (i + 1) t = 0 :=
  hA_all C12j_cfg C12j_A C12j_lev_0 C12j_lev_1 C12j_lev_2 C12j_lev_3 C12j_lev_4 C12j_lev_5

end CFSG.LeanEval.Ore.Fi24S
