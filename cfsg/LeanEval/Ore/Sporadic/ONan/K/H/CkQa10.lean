module

public import LeanEval.Ore.Sporadic.ONan.K.H.Data
public import Mathlib.Tactic.IntervalCases
public import LeanEval.Ore.Sporadic.ONan.K.H.CkQ10_0
public import LeanEval.Ore.Sporadic.ONan.K.H.CkQ10_1
public import LeanEval.Ore.Sporadic.ONan.K.H.CkQ10_2

/-! # Certificate chunk for O'Nan group O'N

One slice of the kernel-checked certificate used in the Ore argument for O'Nan group O'N (every element is a commutator, via class-partition / pair-covering data checked by `decide +kernel`; see the group's top-level file and BLUEPRINT.md). This file proves `pairRowQ_10`: boolean checks of a fixed range of the generated certificate data; the split into small files keeps each kernel evaluation within memory/time limits. The file is machine generated: no hand-written mathematics.
-/

public section

namespace CFSG.LeanEval.Ore.CertKitFast.ONan.K.H

theorem pairRowQ_10 : (List.range data.K).all (fun k => !decide (10 < k) || data.pairOK 10 k) = true := by
  rw [List.all_eq_true]
  intro k hk
  have hK : data.K = 25 := rfl
  rw [List.mem_range, hK] at hk
  interval_cases k
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simpa using (List.all_eq_true.1 qChunk_10_0) 11 (by decide)
  · simpa using (List.all_eq_true.1 qChunk_10_0) 12 (by decide)
  · simpa using (List.all_eq_true.1 qChunk_10_0) 13 (by decide)
  · simpa using (List.all_eq_true.1 qChunk_10_0) 14 (by decide)
  · simpa using (List.all_eq_true.1 qChunk_10_0) 15 (by decide)
  · simpa using (List.all_eq_true.1 qChunk_10_0) 16 (by decide)
  · simpa using (List.all_eq_true.1 qChunk_10_1) 17 (by decide)
  · simpa using (List.all_eq_true.1 qChunk_10_1) 18 (by decide)
  · simpa using (List.all_eq_true.1 qChunk_10_1) 19 (by decide)
  · simpa using (List.all_eq_true.1 qChunk_10_1) 20 (by decide)
  · simpa using (List.all_eq_true.1 qChunk_10_1) 21 (by decide)
  · simpa using (List.all_eq_true.1 qChunk_10_1) 22 (by decide)
  · simpa using (List.all_eq_true.1 qChunk_10_2) 23 (by decide)
  · simpa using (List.all_eq_true.1 qChunk_10_2) 24 (by decide)

end CFSG.LeanEval.Ore.CertKitFast.ONan.K.H
