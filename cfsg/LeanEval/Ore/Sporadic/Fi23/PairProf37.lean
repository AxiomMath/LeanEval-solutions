module

public import LeanEval.Ore.Sporadic.Fi23.PairCnt

/-!
# Fi23 label-count profile of class 37 (generated; `numerics/fi23wit/gen_prof.py`)
-/

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit

theorem prof_37_1 : Fi23Tab.fast.cntF (cs 37) 1 1 = 8208 ∧ Fi23Tab.fast.cntF (cs 37) 1 2 = 39 :=
  prof_of_chunks (cs 37) 1 8208 39 301060 501028 801051 401071 701083 601030 501119 100766 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num)

end CFSG.LeanEval.Ore.Fi23S.Asm
