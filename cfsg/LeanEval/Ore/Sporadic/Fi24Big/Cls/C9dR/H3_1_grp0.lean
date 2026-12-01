module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H3_1_0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H3_1_1
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H3_1_2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H3_1_3
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H3_1_4
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H3_1_5
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H3_1_6

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C9dR_h3_1_g0 : ∀ p ∈ [(0, 35), (35, 39), (74, 32), (106, 35), (141, 44), (185, 38), (223, 20)], (((C9dR_cfg.Ts 4 (C9dR_cfg.E.mc C9dR_cfg.E.idC (repT 3 4071))).drop p.1).take p.2).all ((fun t => C9dR_cfg.subT 1 4 (C9dR_cfg.E.mc C9dR_cfg.E.idC (repT 3 4071)) t == 0)) = true := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact C9dR_h3_1_c0
  · exact C9dR_h3_1_c1
  · exact C9dR_h3_1_c2
  · exact C9dR_h3_1_c3
  · exact C9dR_h3_1_c4
  · exact C9dR_h3_1_c5
  · exact C9dR_h3_1_c6

end CFSG.LeanEval.Ore.Fi24S
