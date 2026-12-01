module

public import LeanEval.Ore.Sporadic.Fi23.PairCnt
public import LeanEval.Ore.Sporadic.Fi23.PairCh_23_3_0
public import LeanEval.Ore.Sporadic.Fi23.PairCh_23_3_1
public import LeanEval.Ore.Sporadic.Fi23.PairCh_23_3_2
public import LeanEval.Ore.Sporadic.Fi23.PairCh_23_3_3
public import LeanEval.Ore.Sporadic.Fi23.PairCh_23_3_4
public import LeanEval.Ore.Sporadic.Fi23.PairCh_23_3_5
public import LeanEval.Ore.Sporadic.Fi23.PairCh_23_3_6
public import LeanEval.Ore.Sporadic.Fi23.PairCh_23_3_7

/-!
# Fi23 label-count profile of class 23 (generated; `numerics/fi23wit/gen_prof.py`)
-/

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit

theorem prof_23_1 : Fi23Tab.fast.cntF (cs 23) 1 1 = 3501 ∧ Fi23Tab.fast.cntF (cs 23) 1 2 = 2 :=
  prof_of_chunks (cs 23) 1 3501 2 452 434 443 445 100416 508 450 100353 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num)

theorem prof_23_3 : Fi23Tab.fast.cntF (cs 23) 3 1 = 4554 ∧ Fi23Tab.fast.cntF (cs 23) 3 2 = 5 :=
  prof_of_chunks (cs 23) 3 4554 5 578 560 600 100601 200577 615 100588 100435 ch_23_3_0 ch_23_3_1 ch_23_3_2 ch_23_3_3 ch_23_3_4 ch_23_3_5 ch_23_3_6 ch_23_3_7
    (by norm_num) (by norm_num)

end CFSG.LeanEval.Ore.Fi23S.Asm
