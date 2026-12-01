module

public import Mathlib.Tactic.IntervalCases
public import LeanEval.Ore.Sporadic.E6Two.CheckB
public import LeanEval.Ore.Sporadic.E6Two.CheckC0
public import LeanEval.Ore.Sporadic.E6Two.CheckC1
public import LeanEval.Ore.Sporadic.E6Two.CheckC2
public import LeanEval.Ore.Sporadic.E6Two.CheckC3
public import LeanEval.Ore.Sporadic.E6Two.CheckP0
public import LeanEval.Ore.Sporadic.E6Two.CheckP1
public import LeanEval.Ore.Sporadic.E6Two.CheckP2
public import LeanEval.Ore.Sporadic.E6Two.CheckP3
public import LeanEval.Ore.Sporadic.E6Two.CheckP4
public import LeanEval.Ore.Sporadic.E6Two.CheckP5
public import LeanEval.Ore.Sporadic.E6Two.CheckP6

public section

namespace CFSG.LeanEval.Ore.CertKit.E6Two

theorem classOK_all : ∀ k < data.K, data.classOK k = true := by
  intro k hk
  have hK : data.K = 38 := rfl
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
  · exact classOK_23
  · exact classOK_24
  · exact classOK_25
  · exact classOK_26
  · exact classOK_27
  · exact classOK_28
  · exact classOK_29
  · exact classOK_30
  · exact classOK_31
  · exact classOK_32
  · exact classOK_33
  · exact classOK_34
  · exact classOK_35
  · exact classOK_36
  · exact classOK_37

theorem row_of {j : ℕ} (h : (List.range data.K).all (fun k => !decide (j < k) || data.pairOK j k) = true)
    {k : ℕ} (hk : k < data.K) (hjk : j < k) : data.pairOK j k = true := by
  have := (List.all_eq_true.1 h) k (List.mem_range.2 hk)
  simpa [hjk] using this

theorem pairOK_all : ∀ j k, j < data.K → k < data.K → j < k → data.pairOK j k = true := by
  intro j k hj hk hjk
  have hK : data.K = 38 := rfl
  have hj' : j < 37 := by omega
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
  · exact row_of pairRow_22 hk hjk
  · exact row_of pairRow_23 hk hjk
  · exact row_of pairRow_24 hk hjk
  · exact row_of pairRow_25 hk hjk
  · exact row_of pairRow_26 hk hjk
  · exact row_of pairRow_27 hk hjk
  · exact row_of pairRow_28 hk hjk
  · exact row_of pairRow_29 hk hjk
  · exact row_of pairRow_30 hk hjk
  · exact row_of pairRow_31 hk hjk
  · exact row_of pairRow_32 hk hjk
  · exact row_of pairRow_33 hk hjk
  · exact row_of pairRow_34 hk hjk
  · exact row_of pairRow_35 hk hjk
  · exact row_of pairRow_36 hk hjk

end CFSG.LeanEval.Ore.CertKit.E6Two
