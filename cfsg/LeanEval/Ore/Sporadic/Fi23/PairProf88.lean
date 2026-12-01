module

public import LeanEval.Ore.Sporadic.Fi23.PairCnt
public import LeanEval.Ore.Sporadic.Fi23.PairCh_88_11_0
public import LeanEval.Ore.Sporadic.Fi23.PairCh_88_11_1
public import LeanEval.Ore.Sporadic.Fi23.PairCh_88_11_2
public import LeanEval.Ore.Sporadic.Fi23.PairCh_88_11_3
public import LeanEval.Ore.Sporadic.Fi23.PairCh_88_11_4
public import LeanEval.Ore.Sporadic.Fi23.PairCh_88_11_5
public import LeanEval.Ore.Sporadic.Fi23.PairCh_88_11_6
public import LeanEval.Ore.Sporadic.Fi23.PairCh_88_11_7

/-!
# Fi23 label-count profile of class 88 (generated; `numerics/fi23wit/gen_prof.py`)
-/

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit

theorem prof_88_11 : Fi23Tab.fast.cntF (cs 88) 11 1 = 0 ∧ Fi23Tab.fast.cntF (cs 88) 11 2 = 3511 :=
  prof_of_chunks (cs 88) 11 0 3511 44300000 46600000 48400000 46700000 46600000 44000000 42300000 32200000 ch_88_11_0 ch_88_11_1 ch_88_11_2 ch_88_11_3 ch_88_11_4 ch_88_11_5 ch_88_11_6 ch_88_11_7
    (by norm_num) (by norm_num)

end CFSG.LeanEval.Ore.Fi23S.Asm
