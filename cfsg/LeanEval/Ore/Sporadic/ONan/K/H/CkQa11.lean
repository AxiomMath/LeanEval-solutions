module

public import LeanEval.Ore.Sporadic.ONan.K.H.Data
public import Mathlib.Tactic.IntervalCases
public import LeanEval.Ore.Sporadic.ONan.K.H.CkQ11_0
public import LeanEval.Ore.Sporadic.ONan.K.H.CkQ11_1
public import LeanEval.Ore.Sporadic.ONan.K.H.CkQ11_2

/-! # Certificate chunk for O'Nan group O'N

One slice of the kernel-checked certificate used in the Ore argument for O'Nan group O'N (every element is a commutator, via class-partition / pair-covering data checked by `decide +kernel`; see the group's top-level file and BLUEPRINT.md). This file proves `pairRowQ_11`: boolean checks of a fixed range of the generated certificate data; the split into small files keeps each kernel evaluation within memory/time limits. The file is machine generated: no hand-written mathematics.
-/

public section

namespace CFSG.LeanEval.Ore.CertKitFast.ONan.K.H

theorem pairRowQ_11 : (List.range data.K).all (fun k => !decide (11 < k) || data.pairOK 11 k) = true := by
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
  · simp
  · simpa using (List.all_eq_true.1 qChunk_11_0) 12 (by decide)
  · simpa using (List.all_eq_true.1 qChunk_11_0) 13 (by decide)
  · simpa using (List.all_eq_true.1 qChunk_11_0) 14 (by decide)
  · simpa using (List.all_eq_true.1 qChunk_11_0) 15 (by decide)
  · simpa using (List.all_eq_true.1 qChunk_11_0) 16 (by decide)
  · simpa using (List.all_eq_true.1 qChunk_11_0) 17 (by decide)
  · simpa using (List.all_eq_true.1 qChunk_11_1) 18 (by decide)
  · simpa using (List.all_eq_true.1 qChunk_11_1) 19 (by decide)
  · simpa using (List.all_eq_true.1 qChunk_11_1) 20 (by decide)
  · simpa using (List.all_eq_true.1 qChunk_11_1) 21 (by decide)
  · simpa using (List.all_eq_true.1 qChunk_11_1) 22 (by decide)
  · simpa using (List.all_eq_true.1 qChunk_11_1) 23 (by decide)
  · simpa using (List.all_eq_true.1 qChunk_11_2) 24 (by decide)

end CFSG.LeanEval.Ore.CertKitFast.ONan.K.H
