module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Defs
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Cover
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Y
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.C4_win

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C9dR_hRc4 : ∀ r ∈ C9dR_Rc 4, RepOK C9dR_cfg 4 r := by
  intro r hr
  have hall := all_of_cover (C9dR_Rc 4) (repBool C9dR_cfg 4) ([(0, 26), (26, 21)]) (chain_cover (by decide +kernel)) C9dR_c4_win
  exact repBool_sound (List.all_eq_true.1 hall r hr)

end CFSG.LeanEval.Ore.Fi24S
