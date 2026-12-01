module

public import LeanEval.Ore.Sporadic.Fi23.PairCnt
public import LeanEval.Ore.Sporadic.Fi23.PairCh_76_2_0
public import LeanEval.Ore.Sporadic.Fi23.PairCh_76_2_1
public import LeanEval.Ore.Sporadic.Fi23.PairCh_76_2_2
public import LeanEval.Ore.Sporadic.Fi23.PairCh_76_2_3
public import LeanEval.Ore.Sporadic.Fi23.PairCh_76_2_4
public import LeanEval.Ore.Sporadic.Fi23.PairCh_76_2_5
public import LeanEval.Ore.Sporadic.Fi23.PairCh_76_2_6
public import LeanEval.Ore.Sporadic.Fi23.PairCh_76_2_7

/-!
# Fi23 label-count profile of class 76 (generated; `numerics/fi23wit/gen_prof.py`)
-/

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit

theorem prof_76_1 : Fi23Tab.fast.cntF (cs 76) 1 1 = 3132 ∧ Fi23Tab.fast.cntF (cs 76) 1 2 = 3 :=
  prof_of_chunks (cs 76) 1 3132 3 100396 416 437 402 100386 408 378 100309 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num)

theorem prof_76_2 : Fi23Tab.fast.cntF (cs 76) 2 1 = 3132 ∧ Fi23Tab.fast.cntF (cs 76) 2 2 = 3 :=
  prof_of_chunks (cs 76) 2 3132 3 100419 418 403 396 100430 384 382 100300 ch_76_2_0 ch_76_2_1 ch_76_2_2 ch_76_2_3 ch_76_2_4 ch_76_2_5 ch_76_2_6 ch_76_2_7
    (by norm_num) (by norm_num)

end CFSG.LeanEval.Ore.Fi23S.Asm
