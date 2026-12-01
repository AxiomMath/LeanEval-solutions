module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.Defs
public import LeanEval.Ore.Sporadic.Fi24Big.ClsSplitK

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem P80_81b_N3_161335_88818_162248 : P80_81b_cfg.sub 3 3 [(false,0,161335),(false,1,88818),(false,2,162248)] = 0 := by decide +kernel

theorem P80_81b_N3_161335_88818_92387 : P80_81b_cfg.sub 3 3 [(false,0,161335),(false,1,88818),(false,2,92387)] = 0 := by decide +kernel

theorem P80_81b_N3_161335_88818_148946 : P80_81b_cfg.sub 3 3 [(false,0,161335),(false,1,88818),(false,2,148946)] = 0 := by decide +kernel

theorem P80_81b_N2_161335_88818 : P80_81b_cfg.sub 4 2 [(false,0,161335),(false,1,88818)] = 0 :=
  sub_succ_zero_kids P80_81b_cfg 3 2 [(false,0,161335),(false,1,88818)] [[(false,2,162248)],[(false,2,92387)],[(false,2,148946)]]
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact P80_81b_N3_161335_88818_162248
      · exact P80_81b_N3_161335_88818_92387
      · exact P80_81b_N3_161335_88818_148946)
    (by decide +kernel)

end CFSG.LeanEval.Ore.Fi24S
