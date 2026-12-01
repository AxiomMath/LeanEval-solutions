module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36aH.Lev0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36aH.Lev1
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36aH.Lev2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36aH.Lev3
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36aH.Lev4
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36aH.Lev5

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000

theorem C36aH_hA : ∀ i < 6, ∀ t ∈ C36aH_cfg.Ts i C36aH_cfg.E.idC, C36aH_cfg.E.dg t i ∈ C36aH_A i ∨
    C36aH_cfg.condK i C36aH_cfg.E.idC t = false ∨ C36aH_cfg.sub (6 - 1 - i) (i + 1) t = 0 :=
  hA_all C36aH_cfg C36aH_A C36aH_lev_0 C36aH_lev_1 C36aH_lev_2 C36aH_lev_3 C36aH_lev_4 C36aH_lev_5

end CFSG.LeanEval.Ore.Fi24S
