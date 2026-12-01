module

public import LeanEval.Ore.Sporadic.Co2.Pairs.P22_23.Data
public import LeanEval.Ore.Sporadic.Co2.Pairs.P22_23.Pc_0
public import LeanEval.Ore.Sporadic.Co2.Pairs.P22_23.Pc_1
public import LeanEval.Ore.Sporadic.Co2.Pairs.P22_23.Pc_2
public import LeanEval.Ore.Sporadic.Co2.Pairs.P22_23.Pc_3

/-! # Certificate chunk for Conway group Co₂

One slice of the kernel-checked certificate used in the Ore argument for Conway group Co₂ (every element is a commutator, via class-partition / pair-covering data checked by `decide +kernel`; see the group's top-level file and BLUEPRINT.md). This file proves `hcs`, `notConj`: boolean checks of a fixed range of the generated certificate data; the split into small files keeps each kernel evaluation within memory/time limits. The file is machine generated: no hand-written mathematics.
-/

public section

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.Co2M.P22_23

open CFSG.Sporadic.SmallF2 CFSG.Sporadic.SmallF2.Native

theorem hcs : chunksAll (fun i => gP ((Std.cd0.Ts.getD 0 []).getD i [])) cuts = true := by
  simp only [cuts, chunksAll, Bool.and_eq_true, decide_eq_true_eq, pc_0, pc_1, pc_2, pc_3, and_true]
  omega

theorem notConj : ∀ r r2 : J DD, RepL DD (evalWL DD C22.kdata.rw) r → RepL DD (evalWL DD C23.kdata.rw) r2 → ¬ IsConj r r2 := by
  intro r r2 hr hr2
  exact not_conj_of_root hMt hMl hMr hr hr2 Std.CF 15 9 (by norm_num) Std.hbs
    (all_mem_of_chunks gP cuts (by rfl) (by decide +kernel) hcs)

end CFSG.LeanEval.Ore.Co2M.P22_23
