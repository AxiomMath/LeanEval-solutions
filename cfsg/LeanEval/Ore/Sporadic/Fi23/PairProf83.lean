module

public import LeanEval.Ore.Sporadic.Fi23.PairCnt
public import LeanEval.Ore.Sporadic.Fi23.PairCh_83_2_0
public import LeanEval.Ore.Sporadic.Fi23.PairCh_83_2_1
public import LeanEval.Ore.Sporadic.Fi23.PairCh_83_2_2
public import LeanEval.Ore.Sporadic.Fi23.PairCh_83_2_3
public import LeanEval.Ore.Sporadic.Fi23.PairCh_83_2_4
public import LeanEval.Ore.Sporadic.Fi23.PairCh_83_2_5
public import LeanEval.Ore.Sporadic.Fi23.PairCh_83_2_6
public import LeanEval.Ore.Sporadic.Fi23.PairCh_83_2_7

/-!
# Fi23 label-count profile of class 83 (generated; `numerics/fi23wit/gen_prof.py`)
-/

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit

theorem prof_83_1 : Fi23Tab.fast.cntF (cs 83) 1 1 = 5211 ∧ Fi23Tab.fast.cntF (cs 83) 1 2 = 12 :=
  prof_of_chunks (cs 83) 1 5211 12 100685 673 300691 659 300706 400628 100671 498 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num)

theorem prof_83_2 : Fi23Tab.fast.cntF (cs 83) 2 1 = 4995 ∧ Fi23Tab.fast.cntF (cs 83) 2 2 = 36 :=
  prof_of_chunks (cs 83) 2 4995 36 600683 300651 500657 100607 400671 900639 400634 400453 ch_83_2_0 ch_83_2_1 ch_83_2_2 ch_83_2_3 ch_83_2_4 ch_83_2_5 ch_83_2_6 ch_83_2_7
    (by norm_num) (by norm_num)

end CFSG.LeanEval.Ore.Fi23S.Asm
