module

public import LeanEval.Ore.Sporadic.Fi23.PairCnt
public import LeanEval.Ore.Sporadic.Fi23.PairCh_96_2_0
public import LeanEval.Ore.Sporadic.Fi23.PairCh_96_2_1
public import LeanEval.Ore.Sporadic.Fi23.PairCh_96_2_2
public import LeanEval.Ore.Sporadic.Fi23.PairCh_96_2_3
public import LeanEval.Ore.Sporadic.Fi23.PairCh_96_2_4
public import LeanEval.Ore.Sporadic.Fi23.PairCh_96_2_5
public import LeanEval.Ore.Sporadic.Fi23.PairCh_96_2_6
public import LeanEval.Ore.Sporadic.Fi23.PairCh_96_2_7

/-!
# Fi23 label-count profile of class 96 (generated; `numerics/fi23wit/gen_prof.py`)
-/

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit

theorem prof_96_1 : Fi23Tab.fast.cntF (cs 96) 1 1 = 3132 ∧ Fi23Tab.fast.cntF (cs 96) 1 2 = 3 :=
  prof_of_chunks (cs 96) 1 3132 3 376 100425 416 100404 401 100397 413 300 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num)

theorem prof_96_2 : Fi23Tab.fast.cntF (cs 96) 2 1 = 3024 ∧ Fi23Tab.fast.cntF (cs 96) 2 2 = 15 :=
  prof_of_chunks (cs 96) 2 3024 15 100375 300393 100392 500408 200368 200416 100391 281 ch_96_2_0 ch_96_2_1 ch_96_2_2 ch_96_2_3 ch_96_2_4 ch_96_2_5 ch_96_2_6 ch_96_2_7
    (by norm_num) (by norm_num)

end CFSG.LeanEval.Ore.Fi23S.Asm
