module

public import LeanEval.Ore.Sporadic.Fi23.PairCnt

/-!
# Fi23 label-count profile of class 8 (generated; `numerics/fi23wit/gen_prof.py`)
-/

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit

theorem prof_8_1 : Fi23Tab.fast.cntF (cs 8) 1 1 = 3870 ∧ Fi23Tab.fast.cntF (cs 8) 1 2 = 1 :=
  prof_of_chunks (cs 8) 1 3870 1 491 518 500 480 510 502 100516 353 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num)

end CFSG.LeanEval.Ore.Fi23S.Asm
