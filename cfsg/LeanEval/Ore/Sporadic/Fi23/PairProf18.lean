module

public import LeanEval.Ore.Sporadic.Fi23.PairCnt

/-!
# Fi23 label-count profile of class 18 (generated; `numerics/fi23wit/gen_prof.py`)
-/

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit

theorem prof_18_1 : Fi23Tab.fast.cntF (cs 18) 1 1 = 7776 ∧ Fi23Tab.fast.cntF (cs 18) 1 2 = 127 :=
  prof_of_chunks (cs 18) 1 7776 127 2100945 1900989 1300975 1901041 1701017 1501009 1501031 800769 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num)

end CFSG.LeanEval.Ore.Fi23S.Asm
