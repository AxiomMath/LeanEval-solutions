module

public import LeanEval.Ore.Sporadic.Fi23.PairCnt
public import LeanEval.Ore.Sporadic.Fi23.PairCh_34_2_0
public import LeanEval.Ore.Sporadic.Fi23.PairCh_34_2_1
public import LeanEval.Ore.Sporadic.Fi23.PairCh_34_2_2
public import LeanEval.Ore.Sporadic.Fi23.PairCh_34_2_3
public import LeanEval.Ore.Sporadic.Fi23.PairCh_34_2_4
public import LeanEval.Ore.Sporadic.Fi23.PairCh_34_2_5
public import LeanEval.Ore.Sporadic.Fi23.PairCh_34_2_6
public import LeanEval.Ore.Sporadic.Fi23.PairCh_34_2_7

/-!
# Fi23 label-count profile of class 34 (generated; `numerics/fi23wit/gen_prof.py`)
-/

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit

theorem prof_34_1 : Fi23Tab.fast.cntF (cs 34) 1 1 = 5211 ∧ Fi23Tab.fast.cntF (cs 34) 1 2 = 12 :=
  prof_of_chunks (cs 34) 1 5211 12 200685 683 200656 300661 659 300666 100692 100509 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num)

theorem prof_34_2 : Fi23Tab.fast.cntF (cs 34) 2 1 = 5211 ∧ Fi23Tab.fast.cntF (cs 34) 2 2 = 12 :=
  prof_of_chunks (cs 34) 2 5211 12 200726 725 200624 300651 694 300695 100643 100453 ch_34_2_0 ch_34_2_1 ch_34_2_2 ch_34_2_3 ch_34_2_4 ch_34_2_5 ch_34_2_6 ch_34_2_7
    (by norm_num) (by norm_num)

end CFSG.LeanEval.Ore.Fi23S.Asm
