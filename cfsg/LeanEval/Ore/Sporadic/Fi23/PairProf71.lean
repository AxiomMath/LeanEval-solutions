module

public import LeanEval.Ore.Sporadic.Fi23.PairCnt
public import LeanEval.Ore.Sporadic.Fi23.PairCh_71_2_0
public import LeanEval.Ore.Sporadic.Fi23.PairCh_71_2_1
public import LeanEval.Ore.Sporadic.Fi23.PairCh_71_2_2
public import LeanEval.Ore.Sporadic.Fi23.PairCh_71_2_3
public import LeanEval.Ore.Sporadic.Fi23.PairCh_71_2_4
public import LeanEval.Ore.Sporadic.Fi23.PairCh_71_2_5
public import LeanEval.Ore.Sporadic.Fi23.PairCh_71_2_6
public import LeanEval.Ore.Sporadic.Fi23.PairCh_71_2_7

/-!
# Fi23 label-count profile of class 71 (generated; `numerics/fi23wit/gen_prof.py`)
-/

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit

theorem prof_71_1 : Fi23Tab.fast.cntF (cs 71) 1 1 = 3843 ∧ Fi23Tab.fast.cntF (cs 71) 1 2 = 4 :=
  prof_of_chunks (cs 71) 1 3843 4 100513 490 514 477 200495 488 100500 366 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num)

theorem prof_71_2 : Fi23Tab.fast.cntF (cs 71) 2 1 = 4995 ∧ Fi23Tab.fast.cntF (cs 71) 2 2 = 36 :=
  prof_of_chunks (cs 71) 2 4995 36 1000653 100650 300691 400605 900674 500642 300628 100452 ch_71_2_0 ch_71_2_1 ch_71_2_2 ch_71_2_3 ch_71_2_4 ch_71_2_5 ch_71_2_6 ch_71_2_7
    (by norm_num) (by norm_num)

end CFSG.LeanEval.Ore.Fi23S.Asm
