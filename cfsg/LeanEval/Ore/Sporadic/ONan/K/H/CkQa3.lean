module

public import LeanEval.Ore.Sporadic.ONan.K.H.Data
public import Mathlib.Tactic.IntervalCases
public import LeanEval.Ore.Sporadic.ONan.K.H.CkQ3_0
public import LeanEval.Ore.Sporadic.ONan.K.H.CkQ3_1
public import LeanEval.Ore.Sporadic.ONan.K.H.CkQ3_2
public import LeanEval.Ore.Sporadic.ONan.K.H.CkQ3_3

/-! # Certificate chunk for O'Nan group O'N

One slice of the kernel-checked certificate used in the Ore argument for O'Nan group O'N (every element is a commutator, via class-partition / pair-covering data checked by `decide +kernel`; see the group's top-level file and BLUEPRINT.md). This file proves `pairRowQ_3`: boolean checks of a fixed range of the generated certificate data; the split into small files keeps each kernel evaluation within memory/time limits. The file is machine generated: no hand-written mathematics.
-/

public section

namespace CFSG.LeanEval.Ore.CertKitFast.ONan.K.H

theorem pairRowQ_3 : (List.range data.K).all (fun k => !decide (3 < k) || data.pairOK 3 k) = true := by
  rw [List.all_eq_true]
  intro k hk
  have hK : data.K = 25 := rfl
  rw [List.mem_range, hK] at hk
  interval_cases k
  · simp
  · simp
  · simp
  · simp
  · simpa using (List.all_eq_true.1 qChunk_3_0) 4 (by decide)
  · simpa using (List.all_eq_true.1 qChunk_3_0) 5 (by decide)
  · simpa using (List.all_eq_true.1 qChunk_3_0) 6 (by decide)
  · simpa using (List.all_eq_true.1 qChunk_3_0) 7 (by decide)
  · simpa using (List.all_eq_true.1 qChunk_3_0) 8 (by decide)
  · simpa using (List.all_eq_true.1 qChunk_3_0) 9 (by decide)
  · simpa using (List.all_eq_true.1 qChunk_3_1) 10 (by decide)
  · simpa using (List.all_eq_true.1 qChunk_3_1) 11 (by decide)
  · simpa using (List.all_eq_true.1 qChunk_3_1) 12 (by decide)
  · simpa using (List.all_eq_true.1 qChunk_3_1) 13 (by decide)
  · simpa using (List.all_eq_true.1 qChunk_3_1) 14 (by decide)
  · simpa using (List.all_eq_true.1 qChunk_3_1) 15 (by decide)
  · simpa using (List.all_eq_true.1 qChunk_3_2) 16 (by decide)
  · simpa using (List.all_eq_true.1 qChunk_3_2) 17 (by decide)
  · simpa using (List.all_eq_true.1 qChunk_3_2) 18 (by decide)
  · simpa using (List.all_eq_true.1 qChunk_3_2) 19 (by decide)
  · simpa using (List.all_eq_true.1 qChunk_3_2) 20 (by decide)
  · simpa using (List.all_eq_true.1 qChunk_3_2) 21 (by decide)
  · simpa using (List.all_eq_true.1 qChunk_3_3) 22 (by decide)
  · simpa using (List.all_eq_true.1 qChunk_3_3) 23 (by decide)
  · simpa using (List.all_eq_true.1 qChunk_3_3) 24 (by decide)

end CFSG.LeanEval.Ore.CertKitFast.ONan.K.H
