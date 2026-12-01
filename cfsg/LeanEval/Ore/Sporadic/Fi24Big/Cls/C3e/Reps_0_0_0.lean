module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Defs
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Data2

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

@[expose] def C3e_Rd_0_0_0 : List (ℕ × List (List ℕ)) := [(5604, [[2], [22, 2, 23, 2], [22, 3, 23, 2]]), (10, [[2, 0, 2, 0], [0, 14, 8, 0, 3], [13, 10, 5, 3]]), (19, [[0, 3, 0, 2], [14, 12, 5, 14, 0], [25, 17, 12, 2]]), (34, [[4, 11, 17, 24, 3], [0, 4, 25, 3, 10, 2], [10, 20, 0, 11, 2]]), (130, [[3, 20, 4, 14, 0], [5, 6, 19, 6, 3], [2, 16, 3, 5, 0]]), (245, [[2, 13, 19, 4, 18, 3], [10, 25, 20, 6, 3], [17, 11, 16, 11, 2]]), (711, [[6, 16, 18, 5, 0], [3, 0, 14, 7, 0], [3, 8, 23, 17, 0]]), (125218, [[0, 11, 6, 8, 7, 2], [23, 4, 14, 12, 2], [21, 16, 2, 23, 0]]), (231629, [[12, 8, 4, 18, 3], [7, 19, 13, 25, 3], [0, 2, 13, 10, 2]])]

theorem C3e_Rok_0_0_0 : C3e_Rd_0_0_0.all (repOKB C3e_cs 0 (C3e_pat 0 0) (C3e_N0 0 0)) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S
