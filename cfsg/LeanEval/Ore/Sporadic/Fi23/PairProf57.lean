module

public import LeanEval.Ore.Sporadic.Fi23.PairCnt
public import LeanEval.Ore.Sporadic.Fi23.PairCh_57_2_0
public import LeanEval.Ore.Sporadic.Fi23.PairCh_57_2_1
public import LeanEval.Ore.Sporadic.Fi23.PairCh_57_2_2
public import LeanEval.Ore.Sporadic.Fi23.PairCh_57_2_3
public import LeanEval.Ore.Sporadic.Fi23.PairCh_57_2_4
public import LeanEval.Ore.Sporadic.Fi23.PairCh_57_2_5
public import LeanEval.Ore.Sporadic.Fi23.PairCh_57_2_6
public import LeanEval.Ore.Sporadic.Fi23.PairCh_57_2_7

/-!
# Fi23 label-count profile of class 57 (generated; `numerics/fi23wit/gen_prof.py`)
-/

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit

theorem prof_57_1 : Fi23Tab.fast.cntF (cs 57) 1 1 = 3132 ∧ Fi23Tab.fast.cntF (cs 57) 1 2 = 3 :=
  prof_of_chunks (cs 57) 1 3132 3 418 100393 405 423 100425 100416 386 266 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num)

theorem prof_57_2 : Fi23Tab.fast.cntF (cs 57) 2 1 = 3024 ∧ Fi23Tab.fast.cntF (cs 57) 2 2 = 15 :=
  prof_of_chunks (cs 57) 2 3024 15 300467 300384 200437 200379 400394 100378 348 237 ch_57_2_0 ch_57_2_1 ch_57_2_2 ch_57_2_3 ch_57_2_4 ch_57_2_5 ch_57_2_6 ch_57_2_7
    (by norm_num) (by norm_num)

end CFSG.LeanEval.Ore.Fi23S.Asm
