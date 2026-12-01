module

public import LeanEval.Ore.Sporadic.Fi23.PairCnt
public import LeanEval.Ore.Sporadic.Fi23.PairCh_60_3_0
public import LeanEval.Ore.Sporadic.Fi23.PairCh_60_3_1
public import LeanEval.Ore.Sporadic.Fi23.PairCh_60_3_2
public import LeanEval.Ore.Sporadic.Fi23.PairCh_60_3_3
public import LeanEval.Ore.Sporadic.Fi23.PairCh_60_3_4
public import LeanEval.Ore.Sporadic.Fi23.PairCh_60_3_5
public import LeanEval.Ore.Sporadic.Fi23.PairCh_60_3_6
public import LeanEval.Ore.Sporadic.Fi23.PairCh_60_3_7

/-!
# Fi23 label-count profile of class 60 (generated; `numerics/fi23wit/gen_prof.py`)
-/

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit

theorem prof_60_1 : Fi23Tab.fast.cntF (cs 60) 1 1 = 3501 ∧ Fi23Tab.fast.cntF (cs 60) 1 2 = 2 :=
  prof_of_chunks (cs 60) 1 3501 2 100429 100471 441 470 476 439 433 342 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num)

theorem prof_60_3 : Fi23Tab.fast.cntF (cs 60) 3 1 = 4500 ∧ Fi23Tab.fast.cntF (cs 60) 3 2 = 11 :=
  prof_of_chunks (cs 60) 3 4500 11 200584 200558 300611 580 100565 100609 200570 423 ch_60_3_0 ch_60_3_1 ch_60_3_2 ch_60_3_3 ch_60_3_4 ch_60_3_5 ch_60_3_6 ch_60_3_7
    (by norm_num) (by norm_num)

end CFSG.LeanEval.Ore.Fi23S.Asm
