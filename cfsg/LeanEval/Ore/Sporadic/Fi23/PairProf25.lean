module

public import LeanEval.Ore.Sporadic.Fi23.PairCnt

/-!
# Fi23 label-count profile of class 25 (generated; `numerics/fi23wit/gen_prof.py`)
-/

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit

theorem prof_25_1 : Fi23Tab.fast.cntF (cs 25) 1 1 = 4905 ∧ Fi23Tab.fast.cntF (cs 25) 1 2 = 6 :=
  prof_of_chunks (cs 25) 1 4905 6 652 100650 200663 200653 586 641 100633 427 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num)

end CFSG.LeanEval.Ore.Fi23S.Asm
