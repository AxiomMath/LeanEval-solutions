module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.C0_0

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C9dR_c0_g0 : ∀ p ∈ [(0, 3)], (((C9dR_Rc 0).drop p.1).take p.2).all (repBool C9dR_cfg 0) = true := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact C9dR_c0_c0

end CFSG.LeanEval.Ore.Fi24S
