module

public import LeanEval.Ore.Sporadic.Fi23.PairCnt
public import LeanEval.Ore.Sporadic.Fi23.PairCh_75_2_0
public import LeanEval.Ore.Sporadic.Fi23.PairCh_75_2_1
public import LeanEval.Ore.Sporadic.Fi23.PairCh_75_2_2
public import LeanEval.Ore.Sporadic.Fi23.PairCh_75_2_3
public import LeanEval.Ore.Sporadic.Fi23.PairCh_75_2_4
public import LeanEval.Ore.Sporadic.Fi23.PairCh_75_2_5
public import LeanEval.Ore.Sporadic.Fi23.PairCh_75_2_6
public import LeanEval.Ore.Sporadic.Fi23.PairCh_75_2_7

/-!
# Fi23 label-count profile of class 75 (generated; `numerics/fi23wit/gen_prof.py`)
-/

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit

theorem prof_75_1 : Fi23Tab.fast.cntF (cs 75) 1 1 = 3843 ∧ Fi23Tab.fast.cntF (cs 75) 1 2 = 4 :=
  prof_of_chunks (cs 75) 1 3843 4 486 498 200499 500 476 504 498 200382 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num)

theorem prof_75_2 : Fi23Tab.fast.cntF (cs 75) 2 1 = 5211 ∧ Fi23Tab.fast.cntF (cs 75) 2 2 = 12 :=
  prof_of_chunks (cs 75) 2 5211 12 100650 100704 200673 100685 100682 100672 200667 300478 ch_75_2_0 ch_75_2_1 ch_75_2_2 ch_75_2_3 ch_75_2_4 ch_75_2_5 ch_75_2_6 ch_75_2_7
    (by norm_num) (by norm_num)

end CFSG.LeanEval.Ore.Fi23S.Asm
