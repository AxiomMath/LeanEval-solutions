module

public import Mathlib.Tactic.IntervalCases
public import LeanEval.Ore.Sporadic.Suz.ChkLab0
public import LeanEval.Ore.Sporadic.Suz.ChkLab1
public import LeanEval.Ore.Sporadic.Suz.ChkLab2
public import LeanEval.Ore.Sporadic.Suz.ChkCover
public import LeanEval.Ore.Sporadic.Suz.ChkTs
public import LeanEval.Ore.Sporadic.Suz.ChkRep0
public import LeanEval.Ore.Sporadic.Suz.ChkRep1
public import LeanEval.Ore.Sporadic.Suz.ChkRep2
public import LeanEval.Ore.Sporadic.Suz.ChkFx0
public import LeanEval.Ore.Sporadic.Suz.ChkFx1
public import LeanEval.Ore.Sporadic.Suz.ChkMisc
public import LeanEval.Ore.Sporadic.Suz.ChkDec0
public import LeanEval.Ore.Sporadic.Suz.ChkCls0
public import LeanEval.Ore.Sporadic.Suz.ChkCls1
public import LeanEval.Ore.Sporadic.Suz.ChkCls2
public import LeanEval.Ore.Sporadic.Suz.ChkCls3
public import LeanEval.Ore.Sporadic.Suz.ChkCls4
public import LeanEval.Ore.Sporadic.Suz.ChkCls5
public import LeanEval.Ore.Sporadic.Suz.ChkCls6
public import LeanEval.Ore.Sporadic.Suz.ChkCls7
public import LeanEval.Ore.Sporadic.Suz.ChkCls8
public import LeanEval.Ore.Sporadic.Suz.ChkCls9
public import LeanEval.Ore.Sporadic.Suz.ChkCls10
public import LeanEval.Ore.Sporadic.Suz.ChkPair0
public import LeanEval.Ore.Sporadic.Suz.ChkPair1
public import LeanEval.Ore.Sporadic.Suz.ChkPair2
public import LeanEval.Ore.Sporadic.Suz.ChkPair3
public import LeanEval.Ore.Sporadic.Suz.ChkPair4
public import LeanEval.Ore.Sporadic.Suz.ChkPair5
public import LeanEval.Ore.Sporadic.Suz.ChkPair6
public import LeanEval.Ore.Sporadic.Suz.ChkPair7
public import LeanEval.Ore.Sporadic.Suz.ChkPair8
public import LeanEval.Ore.Sporadic.Suz.ChkPair9
public import LeanEval.Ore.Sporadic.Suz.ChkPair10
public import LeanEval.Ore.Sporadic.Suz.ChkPair11
public import LeanEval.Ore.Sporadic.Suz.ChkPair12
public import LeanEval.Ore.Sporadic.Suz.ChkPair13
public import LeanEval.Ore.Sporadic.Suz.ChkPairR0
public import LeanEval.Ore.Sporadic.Suz.ChkPairR1
public import LeanEval.Ore.Sporadic.Suz.ChkPairR2
public import LeanEval.Ore.Sporadic.Suz.ChkPairR3
public import LeanEval.Ore.Sporadic.Suz.ChkPairR4
public import LeanEval.Ore.Sporadic.Suz.ChkPairR5
public import LeanEval.Ore.Sporadic.Suz.ChkPairR6
public import LeanEval.Ore.Sporadic.Suz.ChkPairR7
public import LeanEval.Ore.Sporadic.Suz.ChkPairR8
public import LeanEval.Ore.Sporadic.Suz.ChkPairR9
public import LeanEval.Ore.Sporadic.Suz.ChkPairR10
public import LeanEval.Ore.Sporadic.Suz.ChkPairR11
public import LeanEval.Ore.Sporadic.Suz.ChkPairR12
public import LeanEval.Ore.Sporadic.Suz.ChkPairR13
public import LeanEval.Ore.Sporadic.Suz.ChkPairR14
public import LeanEval.Ore.Sporadic.Suz.ChkPairR15
public import LeanEval.Ore.Sporadic.Suz.ChkPairR16
public import LeanEval.Ore.Sporadic.Suz.ChkPairR17
public import LeanEval.Ore.Sporadic.Suz.ChkPairR18
public import LeanEval.Ore.Sporadic.Suz.ChkPairR19
public import LeanEval.Ore.Sporadic.Suz.ChkPairR20
public import LeanEval.Ore.Sporadic.Suz.ChkPairR21
public import LeanEval.Ore.Sporadic.Suz.ChkPairR22
public import LeanEval.Ore.Sporadic.Suz.ChkPairR23
public import LeanEval.Ore.Sporadic.Suz.ChkPairR24
public import LeanEval.Ore.Sporadic.Suz.ChkPairR25
public import LeanEval.Ore.Sporadic.Suz.ChkPairR26
public import LeanEval.Ore.Sporadic.Suz.ChkPairR27
public import LeanEval.Ore.Sporadic.Suz.ChkPairR28
public import LeanEval.Ore.Sporadic.Suz.ChkPairR29
public import LeanEval.Ore.Sporadic.Suz.ChkPairR30
public import LeanEval.Ore.Sporadic.Suz.ChkPairR31
public import LeanEval.Ore.Sporadic.Suz.Agg

/-! # Suz: assembly of the certificate chunks

Combines the generated chunk checks `ChkLab*, ChkRep*, ChkPair*, …` into the full boolean facts (`labInvOK_true`, `repOK_all`, `pairOK_all`, …) required by `ore_of_certs`.
-/

public section

namespace CFSG.LeanEval.Ore.CertKitFast.Suz

theorem labInvOK_true : data.labInvOK = true := by
  unfold CertData.labInvOK
  apply CFSG.LeanEval.Ore.SuzS.all_range_of_forall
  intro i hi
  have hn : data.n = 1782 := rfl
  rw [hn] at hi
  have hc : i / 594 < 3 := by omega
  have key : ∀ c, c < 3 → (List.range' (c * 594) 594).all data.labInvRow = true := by
    intro c hc
    interval_cases c
    · exact lab_0
    · exact lab_1
    · exact lab_2
  have := List.all_eq_true.1 (key (i / 594) hc) i (by rw [List.mem_range'_1]; omega)
  exact this

theorem repOK_all : (List.range data.K).all data.repOK = true := by
  apply CFSG.LeanEval.Ore.SuzS.all_range_of_forall
  intro k hk
  have hK : data.K = 42 := rfl
  rw [hK] at hk
  interval_cases k
  · exact List.all_eq_true.1 rep_0 0 (by decide)
  · exact List.all_eq_true.1 rep_0 1 (by decide)
  · exact List.all_eq_true.1 rep_0 2 (by decide)
  · exact List.all_eq_true.1 rep_0 3 (by decide)
  · exact List.all_eq_true.1 rep_0 4 (by decide)
  · exact List.all_eq_true.1 rep_0 5 (by decide)
  · exact List.all_eq_true.1 rep_0 6 (by decide)
  · exact List.all_eq_true.1 rep_0 7 (by decide)
  · exact List.all_eq_true.1 rep_0 8 (by decide)
  · exact List.all_eq_true.1 rep_0 9 (by decide)
  · exact List.all_eq_true.1 rep_0 10 (by decide)
  · exact List.all_eq_true.1 rep_0 11 (by decide)
  · exact List.all_eq_true.1 rep_0 12 (by decide)
  · exact List.all_eq_true.1 rep_0 13 (by decide)
  · exact List.all_eq_true.1 rep_1 14 (by decide)
  · exact List.all_eq_true.1 rep_1 15 (by decide)
  · exact List.all_eq_true.1 rep_1 16 (by decide)
  · exact List.all_eq_true.1 rep_1 17 (by decide)
  · exact List.all_eq_true.1 rep_1 18 (by decide)
  · exact List.all_eq_true.1 rep_1 19 (by decide)
  · exact List.all_eq_true.1 rep_1 20 (by decide)
  · exact List.all_eq_true.1 rep_1 21 (by decide)
  · exact List.all_eq_true.1 rep_1 22 (by decide)
  · exact List.all_eq_true.1 rep_1 23 (by decide)
  · exact List.all_eq_true.1 rep_1 24 (by decide)
  · exact List.all_eq_true.1 rep_1 25 (by decide)
  · exact List.all_eq_true.1 rep_1 26 (by decide)
  · exact List.all_eq_true.1 rep_1 27 (by decide)
  · exact List.all_eq_true.1 rep_2 28 (by decide)
  · exact List.all_eq_true.1 rep_2 29 (by decide)
  · exact List.all_eq_true.1 rep_2 30 (by decide)
  · exact List.all_eq_true.1 rep_2 31 (by decide)
  · exact List.all_eq_true.1 rep_2 32 (by decide)
  · exact List.all_eq_true.1 rep_2 33 (by decide)
  · exact List.all_eq_true.1 rep_2 34 (by decide)
  · exact List.all_eq_true.1 rep_2 35 (by decide)
  · exact List.all_eq_true.1 rep_2 36 (by decide)
  · exact List.all_eq_true.1 rep_2 37 (by decide)
  · exact List.all_eq_true.1 rep_2 38 (by decide)
  · exact List.all_eq_true.1 rep_2 39 (by decide)
  · exact List.all_eq_true.1 rep_2 40 (by decide)
  · exact List.all_eq_true.1 rep_2 41 (by decide)

theorem fxOK_true : data.fxOK = true := by
  apply CFSG.LeanEval.Ore.SuzS.all_range_of_forall
  intro k hk
  have hK : data.K = 42 := rfl
  rw [hK] at hk
  interval_cases k
  · exact List.all_eq_true.1 fx_0 0 (by decide)
  · exact List.all_eq_true.1 fx_0 1 (by decide)
  · exact List.all_eq_true.1 fx_0 2 (by decide)
  · exact List.all_eq_true.1 fx_0 3 (by decide)
  · exact List.all_eq_true.1 fx_0 4 (by decide)
  · exact List.all_eq_true.1 fx_0 5 (by decide)
  · exact List.all_eq_true.1 fx_0 6 (by decide)
  · exact List.all_eq_true.1 fx_0 7 (by decide)
  · exact List.all_eq_true.1 fx_0 8 (by decide)
  · exact List.all_eq_true.1 fx_0 9 (by decide)
  · exact List.all_eq_true.1 fx_0 10 (by decide)
  · exact List.all_eq_true.1 fx_0 11 (by decide)
  · exact List.all_eq_true.1 fx_0 12 (by decide)
  · exact List.all_eq_true.1 fx_0 13 (by decide)
  · exact List.all_eq_true.1 fx_0 14 (by decide)
  · exact List.all_eq_true.1 fx_0 15 (by decide)
  · exact List.all_eq_true.1 fx_0 16 (by decide)
  · exact List.all_eq_true.1 fx_0 17 (by decide)
  · exact List.all_eq_true.1 fx_0 18 (by decide)
  · exact List.all_eq_true.1 fx_0 19 (by decide)
  · exact List.all_eq_true.1 fx_0 20 (by decide)
  · exact List.all_eq_true.1 fx_1 21 (by decide)
  · exact List.all_eq_true.1 fx_1 22 (by decide)
  · exact List.all_eq_true.1 fx_1 23 (by decide)
  · exact List.all_eq_true.1 fx_1 24 (by decide)
  · exact List.all_eq_true.1 fx_1 25 (by decide)
  · exact List.all_eq_true.1 fx_1 26 (by decide)
  · exact List.all_eq_true.1 fx_1 27 (by decide)
  · exact List.all_eq_true.1 fx_1 28 (by decide)
  · exact List.all_eq_true.1 fx_1 29 (by decide)
  · exact List.all_eq_true.1 fx_1 30 (by decide)
  · exact List.all_eq_true.1 fx_1 31 (by decide)
  · exact List.all_eq_true.1 fx_1 32 (by decide)
  · exact List.all_eq_true.1 fx_1 33 (by decide)
  · exact List.all_eq_true.1 fx_1 34 (by decide)
  · exact List.all_eq_true.1 fx_1 35 (by decide)
  · exact List.all_eq_true.1 fx_1 36 (by decide)
  · exact List.all_eq_true.1 fx_1 37 (by decide)
  · exact List.all_eq_true.1 fx_1 38 (by decide)
  · exact List.all_eq_true.1 fx_1 39 (by decide)
  · exact List.all_eq_true.1 fx_1 40 (by decide)
  · exact List.all_eq_true.1 fx_1 41 (by decide)

theorem classOK_all : ∀ k < data.K, data.classOK k = true := by
  intro k hk
  have hK : data.K = 42 := rfl
  rw [hK] at hk
  interval_cases k
  · exact List.all_eq_true.1 cls_0 0 (by decide)
  · exact List.all_eq_true.1 cls_0 1 (by decide)
  · exact List.all_eq_true.1 cls_0 2 (by decide)
  · exact List.all_eq_true.1 cls_0 3 (by decide)
  · exact List.all_eq_true.1 cls_0 4 (by decide)
  · exact List.all_eq_true.1 cls_0 5 (by decide)
  · exact List.all_eq_true.1 cls_1 6 (by decide)
  · exact List.all_eq_true.1 cls_2 7 (by decide)
  · exact List.all_eq_true.1 cls_2 8 (by decide)
  · exact List.all_eq_true.1 cls_2 9 (by decide)
  · exact List.all_eq_true.1 cls_3 10 (by decide)
  · exact List.all_eq_true.1 cls_4 11 (by decide)
  · exact List.all_eq_true.1 cls_4 12 (by decide)
  · exact List.all_eq_true.1 cls_4 13 (by decide)
  · exact List.all_eq_true.1 cls_4 14 (by decide)
  · exact List.all_eq_true.1 cls_4 15 (by decide)
  · exact List.all_eq_true.1 cls_4 16 (by decide)
  · exact List.all_eq_true.1 cls_4 17 (by decide)
  · exact List.all_eq_true.1 cls_5 18 (by decide)
  · exact List.all_eq_true.1 cls_5 19 (by decide)
  · exact List.all_eq_true.1 cls_6 20 (by decide)
  · exact List.all_eq_true.1 cls_6 21 (by decide)
  · exact List.all_eq_true.1 cls_6 22 (by decide)
  · exact List.all_eq_true.1 cls_6 23 (by decide)
  · exact List.all_eq_true.1 cls_7 24 (by decide)
  · exact List.all_eq_true.1 cls_7 25 (by decide)
  · exact List.all_eq_true.1 cls_7 26 (by decide)
  · exact List.all_eq_true.1 cls_7 27 (by decide)
  · exact List.all_eq_true.1 cls_7 28 (by decide)
  · exact List.all_eq_true.1 cls_7 29 (by decide)
  · exact List.all_eq_true.1 cls_7 30 (by decide)
  · exact List.all_eq_true.1 cls_7 31 (by decide)
  · exact List.all_eq_true.1 cls_7 32 (by decide)
  · exact List.all_eq_true.1 cls_8 33 (by decide)
  · exact List.all_eq_true.1 cls_8 34 (by decide)
  · exact List.all_eq_true.1 cls_8 35 (by decide)
  · exact List.all_eq_true.1 cls_8 36 (by decide)
  · exact List.all_eq_true.1 cls_9 37 (by decide)
  · exact List.all_eq_true.1 cls_9 38 (by decide)
  · exact List.all_eq_true.1 cls_10 39 (by decide)
  · exact List.all_eq_true.1 cls_10 40 (by decide)
  · exact List.all_eq_true.1 cls_10 41 (by decide)

theorem decompOKL_true : data.decompOKL = true := by
  unfold CertData.decompOKL
  rw [Bool.and_eq_true]
  refine ⟨?_, decomp_prod⟩
  apply CFSG.LeanEval.Ore.SuzS.all_range_of_forall
  intro i hi
  have hm : data.m = 6 := rfl
  rw [hm] at hi
  interval_cases i
  · exact decomp_0
  · exact List.all_eq_true.1 decomp_rest 1 (by decide)
  · exact List.all_eq_true.1 decomp_rest 2 (by decide)
  · exact List.all_eq_true.1 decomp_rest 3 (by decide)
  · exact List.all_eq_true.1 decomp_rest 4 (by decide)
  · exact List.all_eq_true.1 decomp_rest 5 (by decide)

theorem pair22 : data.pairOK 21 22 = true := by
  apply CertData.pairOK_of_roots data (by decide) 21 22 56 32 (by norm_num)
  · decide +kernel
  · intro c hc
    interval_cases c
    · exact proots_0
    · exact proots_1
    · exact proots_2
    · exact proots_3
    · exact proots_4
    · exact proots_5
    · exact proots_6
    · exact proots_7
    · exact proots_8
    · exact proots_9
    · exact proots_10
    · exact proots_11
    · exact proots_12
    · exact proots_13
    · exact proots_14
    · exact proots_15
    · exact proots_16
    · exact proots_17
    · exact proots_18
    · exact proots_19
    · exact proots_20
    · exact proots_21
    · exact proots_22
    · exact proots_23
    · exact proots_24
    · exact proots_25
    · exact proots_26
    · exact proots_27
    · exact proots_28
    · exact proots_29
    · exact proots_30
    · exact proots_31

theorem pairOK_all : ∀ j k, j < data.K → k < data.K → j < k → data.pairOK j k = true := by
  intro j k hj hk hjk
  have hK : data.K = 42 := rfl
  have hj' : j < 41 := by omega
  rw [hK] at hk
  have row : ∀ j' , (List.range data.K).all (fun k => !decide (j' < k) || data.pairOK j' k) = true → j' < k → data.pairOK j' k = true := by
    intro j' h hj'k
    have := List.all_eq_true.1 h k (List.mem_range.2 (by rw [hK]; exact hk))
    simpa [hj'k] using this
  interval_cases j
  · exact row _ pair_0 hjk
  · exact row _ pair_1 hjk
  · exact row _ pair_2 hjk
  · exact row _ pair_3 hjk
  · exact row _ pair_4 hjk
  · exact row _ pair_5 hjk
  · exact row _ pair_6 hjk
  · exact row _ pair_7 hjk
  · exact row _ pair_8 hjk
  · exact row _ pair_9 hjk
  · exact row _ pair_10 hjk
  · exact row _ pair_11 hjk
  · exact row _ pair_12 hjk
  · exact row _ pair_13 hjk
  · exact row _ pair_14 hjk
  · exact row _ pair_15 hjk
  · exact row _ pair_16 hjk
  · exact row _ pair_17 hjk
  · exact row _ pair_18 hjk
  · exact row _ pair_19 hjk
  · exact row _ pair_20 hjk
  · by_cases h22 : k = 22
    · subst h22; exact pair22
    · have := List.all_eq_true.1 pair_21 k (List.mem_range.2 (by rw [hK]; exact hk))
      simpa [hjk, h22] using this
  · exact row _ pair_22 hjk
  · exact row _ pair_23 hjk
  · exact row _ pair_24 hjk
  · exact row _ pair_25 hjk
  · exact row _ pair_26 hjk
  · exact row _ pair_27 hjk
  · exact row _ pair_28 hjk
  · exact row _ pair_29 hjk
  · exact row _ pair_30 hjk
  · exact row _ pair_31 hjk
  · exact row _ pair_32 hjk
  · exact row _ pair_33 hjk
  · exact row _ pair_34 hjk
  · exact row _ pair_35 hjk
  · exact row _ pair_36 hjk
  · exact row _ pair_37 hjk
  · exact row _ pair_38 hjk
  · exact row _ pair_39 hjk
  · exact row _ pair_40 hjk

end CFSG.LeanEval.Ore.CertKitFast.Suz
