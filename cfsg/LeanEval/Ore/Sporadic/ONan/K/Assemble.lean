module

public import Mathlib.Tactic.IntervalCases
public import LeanEval.Ore.Sporadic.ONan.K.Link2
public import LeanEval.Ore.Sporadic.ONan.K.H.ChkP
public import LeanEval.Ore.Sporadic.ONan.K.H.ActA0
public import LeanEval.Ore.Sporadic.ONan.K.H.ActA1
public import LeanEval.Ore.Sporadic.ONan.K.H.ActB0
public import LeanEval.Ore.Sporadic.ONan.K.H.ActB1
public import LeanEval.Ore.Sporadic.ONan.K.H.ChkBlk
public import LeanEval.Ore.Sporadic.ONan.K.H.CkLab0
public import LeanEval.Ore.Sporadic.ONan.K.H.CkLab1
public import LeanEval.Ore.Sporadic.ONan.K.H.CkCov
public import LeanEval.Ore.Sporadic.ONan.K.H.CkTs
public import LeanEval.Ore.Sporadic.ONan.K.H.CkFx
public import LeanEval.Ore.Sporadic.ONan.K.H.CkDec
public import LeanEval.Ore.Sporadic.ONan.K.H.CkRep
public import LeanEval.Ore.Sporadic.ONan.K.H.CkSum
public import LeanEval.Ore.Sporadic.ONan.K.H.CkC0
public import LeanEval.Ore.Sporadic.ONan.K.H.CkC1
public import LeanEval.Ore.Sporadic.ONan.K.H.CkC2
public import LeanEval.Ore.Sporadic.ONan.K.H.CkC3
public import LeanEval.Ore.Sporadic.ONan.K.H.CkC4
public import LeanEval.Ore.Sporadic.ONan.K.H.CkC5
public import LeanEval.Ore.Sporadic.ONan.K.H.CkC6
public import LeanEval.Ore.Sporadic.ONan.K.H.CkC7
public import LeanEval.Ore.Sporadic.ONan.K.H.CkC8
public import LeanEval.Ore.Sporadic.ONan.K.H.CkQa2
public import LeanEval.Ore.Sporadic.ONan.K.H.CkQa3
public import LeanEval.Ore.Sporadic.ONan.K.H.CkQa10
public import LeanEval.Ore.Sporadic.ONan.K.H.CkQa11
public import LeanEval.Ore.Sporadic.ONan.K.H.CkQa18
public import LeanEval.Ore.Sporadic.ONan.K.H.CkQa19
public import LeanEval.Ore.Sporadic.ONan.K.H.CkS8_2
public import LeanEval.Ore.Sporadic.ONan.K.H.CkP0
public import LeanEval.Ore.Sporadic.ONan.K.H.CkP1
public import LeanEval.Ore.Sporadic.ONan.K.H.CkP4
public import LeanEval.Ore.Sporadic.ONan.K.H.CkP5
public import LeanEval.Ore.Sporadic.ONan.K.H.CkP6
public import LeanEval.Ore.Sporadic.ONan.K.H.CkP7

/-!
# O'Nan, class certificate of `L3(7):2`: assembly of the kernel checks
-/

public section

set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.CertKitFast.ONan.K.H

theorem classOK_all : ∀ k < data.K, data.classOK k = true := by
  intro k hk
  have hK : data.K = 25 := rfl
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

theorem row_of {j : ℕ} (h : (List.range data.K).all (fun k => !decide (j < k) || data.pairOK j k) = true)
    {k : ℕ} (hk : k < data.K) (hjk : j < k) : data.pairOK j k = true := by
  have := (List.all_eq_true.1 h) k (List.mem_range.2 hk)
  simpa [hjk] using this

theorem row2_of (h : (List.range data.K).all (fun k => !decide (2 < k) || decide (k = 8) || data.pairOK 2 k) = true)
    {k : ℕ} (hk : k < data.K) (hjk : 2 < k) (hk8 : k ≠ 8) : data.pairOK 2 k = true := by
  have := (List.all_eq_true.1 h) k (List.mem_range.2 hk)
  simpa [hjk, hk8] using this

theorem pairOK_main : ∀ j k, j < data.K → k < data.K → j < k → k ≠ 8 ∨ j ≠ 2 → data.pairOK j k = true := by
  intro j k hj hk hjk hne
  have hK : data.K = 25 := rfl
  have hj' : j < 24 := by omega
  interval_cases j
  · exact row_of pairRow_0 hk hjk
  · exact row_of pairRow_1 hk hjk
  · exact row2_of pairRowQ_2 hk hjk (by omega)
  · exact row_of pairRowQ_3 hk hjk
  · exact row_of pairRow_4 hk hjk
  · exact row_of pairRow_5 hk hjk
  · exact row_of pairRow_6 hk hjk
  · exact row_of pairRow_7 hk hjk
  · exact row_of pairRow_8 hk hjk
  · exact row_of pairRow_9 hk hjk
  · exact row_of pairRowQ_10 hk hjk
  · exact row_of pairRowQ_11 hk hjk
  · exact row_of pairRow_12 hk hjk
  · exact row_of pairRow_13 hk hjk
  · exact row_of pairRow_14 hk hjk
  · exact row_of pairRow_15 hk hjk
  · exact row_of pairRow_16 hk hjk
  · exact row_of pairRow_17 hk hjk
  · exact row_of pairRowQ_18 hk hjk
  · exact row_of pairRowQ_19 hk hjk
  · exact row_of pairRow_20 hk hjk
  · exact row_of pairRow_21 hk hjk
  · exact row_of pairRow_22 hk hjk
  · exact row_of pairRow_23 hk hjk


theorem pairOK_all : ∀ j k, j < data.K → k < data.K → j < k →
    data.pairOK j k = true ∨ data.pairOK k j = true := by
  intro j k hj hk hjk
  by_cases h : j = 2 ∧ k = 8
  · obtain ⟨rfl, rfl⟩ := h; exact Or.inr sPair_8_2
  · left
    refine pairOK_main j k hj hk hjk ?_
    by_contra hc; push Not at hc; exact h ⟨hc.2, hc.1⟩

theorem labInvOK_true : data.labInvOK = true := by
  refine labInvOK_of_chunks data 57 8 (by norm_num) (by decide) ?_
  intro j hj
  interval_cases j
  · exact labInvR_0
  · exact labInvR_1
  · exact labInvR_2
  · exact labInvR_3
  · exact labInvR_4
  · exact labInvR_5
  · exact labInvR_6
  · exact labInvR_7

end CFSG.LeanEval.Ore.CertKitFast.ONan.K.H

namespace CFSG.LeanEval.Ore.ONK

open CFSG.LeanEval.Ore.CertKitFast CFSG.LeanEval.Ore.CertKitFast.ONan.K.H CFSG.Sporadic.ON

theorem ptsOK_true : Pom.ptsOK = true := by
  refine ptsOK_of_chunks Pom 798 8 (by norm_num) (by decide) ?_
  intro j hj
  interval_cases j
  · exact pts_0
  · exact pts_1
  · exact pts_2
  · exact pts_3
  · exact pts_4
  · exact pts_5
  · exact pts_6
  · exact pts_7

theorem actA_true : Pom.actOK wAd TAd = true := by
  refine actOK_of_chunks Pom wAd TAd 798 8 (by norm_num) (by decide) ?_
  intro j hj
  interval_cases j
  · exact actA_0
  · exact actA_1
  · exact actA_2
  · exact actA_3
  · exact actA_4
  · exact actA_5
  · exact actA_6
  · exact actA_7

theorem actB_true : Pom.actOK wBd TBd = true := by
  refine actOK_of_chunks Pom wBd TBd 798 8 (by norm_num) (by decide) ?_
  intro j hj
  interval_cases j
  · exact actB_0
  · exact actB_1
  · exact actB_2
  · exact actB_3
  · exact actB_4
  · exact actB_5
  · exact actB_6
  · exact actB_7

end CFSG.LeanEval.Ore.ONK
