module

public import LeanEval.Ore.Sporadic.ONan.K.H.Data
public import Mathlib.Tactic.IntervalCases
public import LeanEval.Ore.Sporadic.ONan.K.H.CkR2_3
public import LeanEval.Ore.Sporadic.ONan.K.H.CkR2_4
public import LeanEval.Ore.Sporadic.ONan.K.H.CkR2_5
public import LeanEval.Ore.Sporadic.ONan.K.H.CkR2_6
public import LeanEval.Ore.Sporadic.ONan.K.H.CkR2_7
public import LeanEval.Ore.Sporadic.ONan.K.H.CkQ2_1
public import LeanEval.Ore.Sporadic.ONan.K.H.CkQ2_2
public import LeanEval.Ore.Sporadic.ONan.K.H.CkQ2_3

/-! # Certificate chunk for O'Nan group O'N

One slice of the kernel-checked certificate used in the Ore argument for O'Nan group O'N (every element is a commutator, via class-partition / pair-covering data checked by `decide +kernel`; see the group's top-level file and BLUEPRINT.md). This file proves `pairRowQ_2`: boolean checks of a fixed range of the generated certificate data; the split into small files keeps each kernel evaluation within memory/time limits. The file is machine generated: no hand-written mathematics.
-/

public section

namespace CFSG.LeanEval.Ore.CertKitFast.ONan.K.H

theorem pairRowQ_2 : (List.range data.K).all (fun k => !decide (2 < k) || decide (k = 8) || data.pairOK 2 k) = true := by
  rw [List.all_eq_true]
  intro k hk
  have hK : data.K = 25 := rfl
  rw [List.mem_range, hK] at hk
  interval_cases k
  · simp
  · simp
  · simp
  · simp [rPair_2_3]
  · simp [rPair_2_4]
  · simp [rPair_2_5]
  · simp [rPair_2_6]
  · simp [rPair_2_7]
  · simp
  · simpa using (List.all_eq_true.1 qChunk_2_1) 9 (by decide)
  · simpa using (List.all_eq_true.1 qChunk_2_1) 10 (by decide)
  · simpa using (List.all_eq_true.1 qChunk_2_1) 11 (by decide)
  · simpa using (List.all_eq_true.1 qChunk_2_1) 12 (by decide)
  · simpa using (List.all_eq_true.1 qChunk_2_1) 13 (by decide)
  · simpa using (List.all_eq_true.1 qChunk_2_1) 14 (by decide)
  · simpa using (List.all_eq_true.1 qChunk_2_2) 15 (by decide)
  · simpa using (List.all_eq_true.1 qChunk_2_2) 16 (by decide)
  · simpa using (List.all_eq_true.1 qChunk_2_2) 17 (by decide)
  · simpa using (List.all_eq_true.1 qChunk_2_2) 18 (by decide)
  · simpa using (List.all_eq_true.1 qChunk_2_2) 19 (by decide)
  · simpa using (List.all_eq_true.1 qChunk_2_2) 20 (by decide)
  · simpa using (List.all_eq_true.1 qChunk_2_3) 21 (by decide)
  · simpa using (List.all_eq_true.1 qChunk_2_3) 22 (by decide)
  · simpa using (List.all_eq_true.1 qChunk_2_3) 23 (by decide)
  · simpa using (List.all_eq_true.1 qChunk_2_3) 24 (by decide)

end CFSG.LeanEval.Ore.CertKitFast.ONan.K.H
