module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Defs

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C3e_hv : (Fi24Tables.pathR fi24_checks).Valid C3e_cs := by
  intro a ha
  simp only [C3e_cs, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem C3e_cset2 : (Cset (GpR fi24T.π) ((Fi24Tables.pathR fi24_checks).perm C3e_cs) 2).card ≤ 1 := by
  refine cset2_le_one C3e_hv C3e_ders C3e_sel C3e_hQ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

theorem C3e_mis831 : ¬ Live (GpR fi24T.π) ((Fi24Tables.pathR fi24_checks).perm C3e_cs) 1 831 := by
  refine not_live_mismatch C3e_hv C3e_ders 0 39 ?_
  decide +kernel

theorem C3e_mis5435 : ¬ Live (GpR fi24T.π) ((Fi24Tables.pathR fi24_checks).perm C3e_cs) 1 5435 := by
  refine not_live_mismatch C3e_hv C3e_ders 0 39 ?_
  decide +kernel

theorem C3e_hrho : (Fi24Tables.pathR fi24_checks).Valid C3e_rho42 := by
  intro a ha
  simp only [C3e_rho42, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem C3e_sift42 : ¬ Live (GpR fi24T.π) ((Fi24Tables.pathR fi24_checks).perm C3e_cs) 1 42 := by
  refine not_live_sift (r := 42) C3e_hv C3e_ders (by norm_num) C3e_sel C3e_hQ42 104495 171096 108437 185823
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    C3e_hrho ?_ ?_
  · decide +kernel
  · decide +kernel

end CFSG.LeanEval.Ore.Fi24S
