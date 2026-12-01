module

public import LeanEval.Ore.Sporadic.Fi23.PairCnt
public import LeanEval.Ore.Sporadic.Fi23.PairCh_43_11_0
public import LeanEval.Ore.Sporadic.Fi23.PairCh_43_11_1
public import LeanEval.Ore.Sporadic.Fi23.PairCh_43_11_2
public import LeanEval.Ore.Sporadic.Fi23.PairCh_43_11_3
public import LeanEval.Ore.Sporadic.Fi23.PairCh_43_11_4
public import LeanEval.Ore.Sporadic.Fi23.PairCh_43_11_5
public import LeanEval.Ore.Sporadic.Fi23.PairCh_43_11_6
public import LeanEval.Ore.Sporadic.Fi23.PairCh_43_11_7

/-!
# Fi23 label-count profile of class 43 (generated; `numerics/fi23wit/gen_prof.py`)
-/

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit

theorem prof_43_11 : Fi23Tab.fast.cntF (cs 43) 11 1 = 0 ∧ Fi23Tab.fast.cntF (cs 43) 11 2 = 3511 :=
  prof_of_chunks (cs 43) 11 0 3511 45100000 42500000 45700000 47200000 48100000 45400000 43500000 33600000 ch_43_11_0 ch_43_11_1 ch_43_11_2 ch_43_11_3 ch_43_11_4 ch_43_11_5 ch_43_11_6 ch_43_11_7
    (by norm_num) (by norm_num)

end CFSG.LeanEval.Ore.Fi23S.Asm
