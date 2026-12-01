module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Defs
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Cover
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Y
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A2_win

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C9dR_hA2 : ∀ t ∈ C9dR_cfg.Ts 2 C9dR_cfg.E.idC, C9dR_cfg.E.dg t 2 ∈ C9dR_A 2 ∨ C9dR_cfg.condK 2 C9dR_cfg.E.idC t = false ∨
    C9dR_cfg.sub (6 - 1 - 2) (2 + 1) t = 0 ∨ C9dR_cfg.E.dg t 2 ∈ C9dR_R 2 ++ (C9dR_Fo 2).map (fun e => e.1) := by
  exact hA_of_cover C9dR_cfg (C9dR_A 2) (C9dR_V 2) 2 ([(0, 1)]) (chain_cover (by decide +kernel)) C9dR_a2_win

end CFSG.LeanEval.Ore.Fi24S
