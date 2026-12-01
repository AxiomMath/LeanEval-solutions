module

public import Mathlib.Tactic.IntervalCases
public import LeanEval.Ore.Sporadic.McL.CheckB
public import LeanEval.Ore.Sporadic.McL.CheckC0
public import LeanEval.Ore.Sporadic.McL.CheckC1
public import LeanEval.Ore.Sporadic.McL.CheckC2
public import LeanEval.Ore.Sporadic.McL.CheckC3
public import LeanEval.Ore.Sporadic.McL.CheckP0
public import LeanEval.Ore.Sporadic.McL.CheckP1
public import LeanEval.Ore.Sporadic.McL.CheckP2
public import LeanEval.Ore.Sporadic.McL.CheckP3
public import LeanEval.Ore.Sporadic.McL.CheckP4
public import LeanEval.Ore.Sporadic.McL.CheckP5

/-! # Certificate chunk for McLaughlin group McL

One slice of the kernel-checked certificate used in the Ore argument for McLaughlin group McL (every element is a commutator, via class-partition / pair-covering data checked by `decide +kernel`; see the group's top-level file and BLUEPRINT.md). This file proves `classOK_all`, `row_of`, `pairOK_all`: boolean checks of a fixed range of the generated certificate data; the split into small files keeps each kernel evaluation within memory/time limits. The file is machine generated: no hand-written mathematics.
-/

public section

namespace CFSG.LeanEval.Ore.CertKit.McL

theorem classOK_all : ∀ k < data.K, data.classOK k = true := by
  intro k hk
  have hK : data.K = 23 := rfl
  rw [hK] at hk
  interval_cases k
  · exact classOK_0
  · exact classOK_1
  · exact classOK_2
  · exact classOK_3
  · exact classOK_4
  · exact classOK_5
  · exact classOK_6
  · exact classOK_7
  · exact classOK_8
  · exact classOK_9
  · exact classOK_10
  · exact classOK_11
  · exact classOK_12
  · exact classOK_13
  · exact classOK_14
  · exact classOK_15
  · exact classOK_16
  · exact classOK_17
  · exact classOK_18
  · exact classOK_19
  · exact classOK_20
  · exact classOK_21
  · exact classOK_22

theorem row_of {j : ℕ} (h : (List.range data.K).all (fun k => !decide (j < k) || data.pairOK j k) = true)
    {k : ℕ} (hk : k < data.K) (hjk : j < k) : data.pairOK j k = true := by
  have := (List.all_eq_true.1 h) k (List.mem_range.2 hk)
  simpa [hjk] using this

theorem pairOK_all : ∀ j k, j < data.K → k < data.K → j < k → data.pairOK j k = true := by
  intro j k hj hk hjk
  have hK : data.K = 23 := rfl
  have hj' : j < 22 := by omega
  interval_cases j
  · exact row_of pairRow_0 hk hjk
  · exact row_of pairRow_1 hk hjk
  · exact row_of pairRow_2 hk hjk
  · exact row_of pairRow_3 hk hjk
  · exact row_of pairRow_4 hk hjk
  · exact row_of pairRow_5 hk hjk
  · exact row_of pairRow_6 hk hjk
  · exact row_of pairRow_7 hk hjk
  · exact row_of pairRow_8 hk hjk
  · exact row_of pairRow_9 hk hjk
  · exact row_of pairRow_10 hk hjk
  · exact row_of pairRow_11 hk hjk
  · exact row_of pairRow_12 hk hjk
  · exact row_of pairRow_13 hk hjk
  · exact row_of pairRow_14 hk hjk
  · exact row_of pairRow_15 hk hjk
  · exact row_of pairRow_16 hk hjk
  · exact row_of pairRow_17 hk hjk
  · exact row_of pairRow_18 hk hjk
  · exact row_of pairRow_19 hk hjk
  · exact row_of pairRow_20 hk hjk
  · exact row_of pairRow_21 hk hjk

end CFSG.LeanEval.Ore.CertKit.McL
