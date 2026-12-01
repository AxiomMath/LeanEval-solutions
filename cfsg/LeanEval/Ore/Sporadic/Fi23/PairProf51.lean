module

public import LeanEval.Ore.Sporadic.Fi23.PairCnt

/-!
# Fi23 label-count profile of class 51 (generated; `numerics/fi23wit/gen_prof.py`)
-/

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit

theorem prof_51_1 : Fi23Tab.fast.cntF (cs 51) 1 1 = 2187 ∧ Fi23Tab.fast.cntF (cs 51) 1 2 = 28 :=
  prof_of_chunks (cs 51) 1 2187 28 200262 300292 200278 200294 400300 600285 400270 500206 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num)

end CFSG.LeanEval.Ore.Fi23S.Asm
