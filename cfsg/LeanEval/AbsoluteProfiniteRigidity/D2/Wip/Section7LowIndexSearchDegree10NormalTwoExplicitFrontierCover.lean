module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree10NormalTwoExplicitFrontierData

@[expose] public section

/-! Structural cover of the materialized degree-ten frontier. -/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

def sameFrontierStateB {n : ℕ}
    (s t : InvolutionFrontierState n) : Bool :=
  decide (s.fuel = t.fuel) &&
    decide (s.remaining = t.remaining) &&
    (List.finRange n).all fun i => decide (s.value i = t.value i)

def sameFrontierStateListsB {n : ℕ} :
    List (InvolutionFrontierState n) →
      List (InvolutionFrontierState n) → Bool
  | [], [] => true
  | s :: ss, t :: ts =>
      sameFrontierStateB s t && sameFrontierStateListsB ss ts
  | _, _ => false

theorem frontierState_eq_of_sameB {n : ℕ}
    (s t : InvolutionFrontierState n)
    (h : sameFrontierStateB s t = true) : s = t := by
  rw [sameFrontierStateB, Bool.and_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨⟨hfuel, hremaining⟩, hvalue⟩
  have hfuel' := of_decide_eq_true hfuel
  have hremaining' := of_decide_eq_true hremaining
  have hvalue' : s.value = t.value := by
    apply Equiv.ext
    intro i
    rw [List.all_eq_true] at hvalue
    exact of_decide_eq_true (hvalue i (by simp))
  cases s
  cases t
  cases hfuel'
  cases hremaining'
  cases hvalue'
  rfl

theorem frontierStateLists_eq_of_sameB {n : ℕ}
    (ss ts : List (InvolutionFrontierState n))
    (h : sameFrontierStateListsB ss ts = true) : ss = ts := by
  induction ss generalizing ts with
  | nil => cases ts <;> simp [sameFrontierStateListsB] at h ⊢
  | cons s ss ih =>
      cases ts with
      | nil => simp [sameFrontierStateListsB] at h
      | cons t ts =>
          rw [sameFrontierStateListsB, Bool.and_eq_true] at h
          rw [frontierState_eq_of_sameB s t h.1, ih ts h.2]

def degreeTenNormalTwoRootChoices : List (Fin 10) :=
  (List.finRange 10).tail

def degreeTenNormalTwoFixedRootBranch :
    List (InvolutionFrontierState 10) :=
  compatibleInvolutionFrontierStatesAux normalTenTwo 9 10
    degreeTenNormalTwoRootChoices 1

def degreeTenNormalTwoPairedRootBranch (c : Fin 10) :
    List (InvolutionFrontierState 10) :=
  compatibleInvolutionFrontierStatesAux normalTenTwo 9 10
    (degreeTenNormalTwoRootChoices.erase c) (Equiv.swap 0 c * 1)

def degreeTenNormalTwoPairedRootSuffix (k : ℕ) :
    List (InvolutionFrontierState 10) :=
  (degreeTenNormalTwoRootChoices.drop k).flatMap
    degreeTenNormalTwoPairedRootBranch

def degreeTenNormalTwoSecondBranch (rootMate nextMate : Fin 10) :
    List (InvolutionFrontierState 10) :=
  let remaining := degreeTenNormalTwoRootChoices.erase rootMate
  match remaining with
  | [] => []
  | a :: rest =>
      compatibleInvolutionFrontierStatesAux normalTenTwo 8 9
        (rest.erase nextMate)
        (Equiv.swap a nextMate * (Equiv.swap 0 rootMate * 1))

def degreeTenNormalTwoThirdFixedBranch (rootMate nextMate : Fin 10) :
    List (InvolutionFrontierState 10) :=
  let remaining₁ := degreeTenNormalTwoRootChoices.erase rootMate
  match remaining₁ with
  | [] => []
  | a₁ :: rest₁ =>
      let remaining₂ := rest₁.erase nextMate
      let b₂ := Equiv.swap a₁ nextMate * (Equiv.swap 0 rootMate * 1)
      match remaining₂ with
      | [] => []
      | _ :: rest₂ =>
          compatibleInvolutionFrontierStatesAux normalTenTwo 7 8 rest₂ b₂

def degreeTenNormalTwoThirdPairedBranch
    (rootMate nextMate lastMate : Fin 10) :
    List (InvolutionFrontierState 10) :=
  let remaining₁ := degreeTenNormalTwoRootChoices.erase rootMate
  match remaining₁ with
  | [] => []
  | a₁ :: rest₁ =>
      let remaining₂ := rest₁.erase nextMate
      let b₂ := Equiv.swap a₁ nextMate * (Equiv.swap 0 rootMate * 1)
      match remaining₂ with
      | [] => []
      | a₂ :: rest₂ =>
          compatibleInvolutionFrontierStatesAux normalTenTwo 7 8
            (rest₂.erase lastMate) (Equiv.swap a₂ lastMate * b₂)

theorem degreeTen_normalTwo_frontier_root_partial :
    partialCubeCompatibleB normalTenTwo 1 (List.finRange 10) = true := by
  rfl

theorem degreeTen_normalTwo_frontier_root_cover :
    compatibleInvolutionFrontierStates 10 normalTenTwo =
      degreeTenNormalTwoFixedRootBranch ++
        degreeTenNormalTwoPairedRootSuffix 0 := by
  change compatibleInvolutionFrontierStatesAux normalTenTwo 10 11
    (List.finRange 10) 1 = _
  rw [compatibleInvolutionFrontierStatesAux.eq_def]
  simp only
  rw [if_pos degreeTen_normalTwo_frontier_root_partial]
  rfl

theorem degreeTen_normalTwo_frontier_pairedRoot_one_cover :
    degreeTenNormalTwoPairedRootBranch 1 =
      degreeTenNormalTwoSecondBranch 1 6 ++
      degreeTenNormalTwoSecondBranch 1 7 ++
      degreeTenNormalTwoSecondBranch 1 8 ++
      degreeTenNormalTwoSecondBranch 1 9 := by
  change compatibleInvolutionFrontierStatesAux normalTenTwo 9 10
    [2, 3, 4, 5, 6, 7, 8, 9] (Equiv.swap 0 1 * 1) = _
  rw [compatibleInvolutionFrontierStatesAux.eq_def]
  simp only
  have hpartial : partialCubeCompatibleB normalTenTwo
      (Equiv.swap 0 1 * 1) [2, 3, 4, 5, 6, 7, 8, 9] = true := by
    rfl
  rw [if_pos hpartial]
  have hfixed :
      compatibleInvolutionFrontierStatesAux normalTenTwo 8 9
        [3, 4, 5, 6, 7, 8, 9] (Equiv.swap 0 1 * 1) = [] := by
    rfl
  have hthree :
      compatibleInvolutionFrontierStatesAux normalTenTwo 8 9
        ([3, 4, 5, 6, 7, 8, 9].erase 3)
        (Equiv.swap 2 3 * (Equiv.swap 0 1 * 1)) = [] := by
    rfl
  have hfour :
      compatibleInvolutionFrontierStatesAux normalTenTwo 8 9
        ([3, 4, 5, 6, 7, 8, 9].erase 4)
        (Equiv.swap 2 4 * (Equiv.swap 0 1 * 1)) = [] := by
    rfl
  have hfive :
      compatibleInvolutionFrontierStatesAux normalTenTwo 8 9
        ([3, 4, 5, 6, 7, 8, 9].erase 5)
        (Equiv.swap 2 5 * (Equiv.swap 0 1 * 1)) = [] := by
    rfl
  simp only [List.flatMap_cons, List.flatMap_nil]
  rw [hfixed, hthree, hfour, hfive]
  simp only [List.nil_append]
  have hsix : degreeTenNormalTwoSecondBranch 1 6 =
      compatibleInvolutionFrontierStatesAux normalTenTwo 8 9
        ([3, 4, 5, 6, 7, 8, 9].erase 6)
        (Equiv.swap 2 6 * (Equiv.swap 0 1 * 1)) := by rfl
  have hseven : degreeTenNormalTwoSecondBranch 1 7 =
      compatibleInvolutionFrontierStatesAux normalTenTwo 8 9
        ([3, 4, 5, 6, 7, 8, 9].erase 7)
        (Equiv.swap 2 7 * (Equiv.swap 0 1 * 1)) := by rfl
  have height : degreeTenNormalTwoSecondBranch 1 8 =
      compatibleInvolutionFrontierStatesAux normalTenTwo 8 9
        ([3, 4, 5, 6, 7, 8, 9].erase 8)
        (Equiv.swap 2 8 * (Equiv.swap 0 1 * 1)) := by rfl
  have hnine : degreeTenNormalTwoSecondBranch 1 9 =
      compatibleInvolutionFrontierStatesAux normalTenTwo 8 9
        ([3, 4, 5, 6, 7, 8, 9].erase 9)
        (Equiv.swap 2 9 * (Equiv.swap 0 1 * 1)) := by rfl
  rw [hsix, hseven, height, hnine]
  simp only [List.append_assoc, List.append_nil]

theorem degreeTen_normalTwo_frontier_pairedRoot_two_cover :
    degreeTenNormalTwoPairedRootBranch 2 =
      degreeTenNormalTwoSecondBranch 2 6 ++
      degreeTenNormalTwoSecondBranch 2 7 ++
      degreeTenNormalTwoSecondBranch 2 8 ++
      degreeTenNormalTwoSecondBranch 2 9 := by
  change compatibleInvolutionFrontierStatesAux normalTenTwo 9 10
    [1, 3, 4, 5, 6, 7, 8, 9] (Equiv.swap 0 2 * 1) = _
  rw [compatibleInvolutionFrontierStatesAux.eq_def]
  simp only
  have hpartial : partialCubeCompatibleB normalTenTwo
      (Equiv.swap 0 2 * 1) [1, 3, 4, 5, 6, 7, 8, 9] = true := by
    rfl
  rw [if_pos hpartial]
  have hfixed :
      compatibleInvolutionFrontierStatesAux normalTenTwo 8 9
        [3, 4, 5, 6, 7, 8, 9] (Equiv.swap 0 2 * 1) = [] := by
    rfl
  have hthree :
      compatibleInvolutionFrontierStatesAux normalTenTwo 8 9
        ([3, 4, 5, 6, 7, 8, 9].erase 3)
        (Equiv.swap 1 3 * (Equiv.swap 0 2 * 1)) = [] := by
    rfl
  have hfour :
      compatibleInvolutionFrontierStatesAux normalTenTwo 8 9
        ([3, 4, 5, 6, 7, 8, 9].erase 4)
        (Equiv.swap 1 4 * (Equiv.swap 0 2 * 1)) = [] := by
    rfl
  have hfive :
      compatibleInvolutionFrontierStatesAux normalTenTwo 8 9
        ([3, 4, 5, 6, 7, 8, 9].erase 5)
        (Equiv.swap 1 5 * (Equiv.swap 0 2 * 1)) = [] := by
    rfl
  simp only [List.flatMap_cons, List.flatMap_nil]
  rw [hfixed, hthree, hfour, hfive]
  simp only [List.nil_append]
  have hsix : degreeTenNormalTwoSecondBranch 2 6 =
      compatibleInvolutionFrontierStatesAux normalTenTwo 8 9
        ([3, 4, 5, 6, 7, 8, 9].erase 6)
        (Equiv.swap 1 6 * (Equiv.swap 0 2 * 1)) := by rfl
  have hseven : degreeTenNormalTwoSecondBranch 2 7 =
      compatibleInvolutionFrontierStatesAux normalTenTwo 8 9
        ([3, 4, 5, 6, 7, 8, 9].erase 7)
        (Equiv.swap 1 7 * (Equiv.swap 0 2 * 1)) := by rfl
  have height : degreeTenNormalTwoSecondBranch 2 8 =
      compatibleInvolutionFrontierStatesAux normalTenTwo 8 9
        ([3, 4, 5, 6, 7, 8, 9].erase 8)
        (Equiv.swap 1 8 * (Equiv.swap 0 2 * 1)) := by rfl
  have hnine : degreeTenNormalTwoSecondBranch 2 9 =
      compatibleInvolutionFrontierStatesAux normalTenTwo 8 9
        ([3, 4, 5, 6, 7, 8, 9].erase 9)
        (Equiv.swap 1 9 * (Equiv.swap 0 2 * 1)) := by rfl
  rw [hsix, hseven, height, hnine]
  simp only [List.append_assoc, List.append_nil]

theorem degreeTen_normalTwo_frontier_block_data_00 :
    degreeTenNormalTwoFixedRootBranch.take 10 =
      degreeTenNormalTwoFrontierBlock00 := by
  apply frontierStateLists_eq_of_sameB
  rfl

theorem degreeTen_normalTwo_frontier_block_data_01 :
    degreeTenNormalTwoFixedRootBranch.drop 10 =
      degreeTenNormalTwoFrontierBlock01 := by
  apply frontierStateLists_eq_of_sameB
  rfl

theorem degreeTen_normalTwo_frontier_block_data_02 :
    degreeTenNormalTwoSecondBranch 1 6 =
      degreeTenNormalTwoFrontierBlock02 := by
  apply frontierStateLists_eq_of_sameB
  rfl

theorem degreeTen_normalTwo_frontier_block_data_03 :
    degreeTenNormalTwoSecondBranch 1 7 =
      degreeTenNormalTwoFrontierBlock03 := by
  apply frontierStateLists_eq_of_sameB
  rfl

theorem degreeTen_normalTwo_frontier_block_data_04 :
    degreeTenNormalTwoSecondBranch 1 8 =
      degreeTenNormalTwoFrontierBlock04 := by
  apply frontierStateLists_eq_of_sameB
  rfl

theorem degreeTen_normalTwo_frontier_block_data_05 :
    degreeTenNormalTwoSecondBranch 1 9 =
      degreeTenNormalTwoFrontierBlock05 := by
  apply frontierStateLists_eq_of_sameB
  rfl

theorem degreeTen_normalTwo_frontier_block_data_06 :
    degreeTenNormalTwoSecondBranch 2 6 =
      degreeTenNormalTwoFrontierBlock06 := by
  apply frontierStateLists_eq_of_sameB
  rfl

theorem degreeTen_normalTwo_frontier_block_data_07 :
    degreeTenNormalTwoSecondBranch 2 7 =
      degreeTenNormalTwoFrontierBlock07 := by
  apply frontierStateLists_eq_of_sameB
  rfl

theorem degreeTen_normalTwo_frontier_block_data_08 :
    degreeTenNormalTwoSecondBranch 2 8 =
      degreeTenNormalTwoFrontierBlock08 := by
  apply frontierStateLists_eq_of_sameB
  rfl

theorem degreeTen_normalTwo_frontier_block_data_09 :
    degreeTenNormalTwoSecondBranch 2 9 =
      degreeTenNormalTwoFrontierBlock09 := by
  apply frontierStateLists_eq_of_sameB
  rfl

theorem degreeTen_normalTwo_frontier_block_data_10 :
    degreeTenNormalTwoPairedRootBranch 3 ++
      degreeTenNormalTwoPairedRootBranch 4 ++
      degreeTenNormalTwoPairedRootBranch 5 =
        degreeTenNormalTwoFrontierBlock10 := by
  apply frontierStateLists_eq_of_sameB
  rfl

theorem degreeTen_normalTwo_frontier_block_data_11 :
    degreeTenNormalTwoPairedRootBranch 6 =
      degreeTenNormalTwoFrontierBlock11 := by
  apply frontierStateLists_eq_of_sameB
  rfl

theorem degreeTen_normalTwo_frontier_block_data_12 :
    degreeTenNormalTwoPairedRootBranch 7 =
      degreeTenNormalTwoFrontierBlock12 := by
  apply frontierStateLists_eq_of_sameB
  rfl

theorem degreeTen_normalTwo_frontier_block_data_13 :
    degreeTenNormalTwoPairedRootBranch 8 =
      degreeTenNormalTwoFrontierBlock13 := by
  apply frontierStateLists_eq_of_sameB
  rfl

theorem degreeTen_normalTwo_frontier_block_data_14 :
    degreeTenNormalTwoPairedRootBranch 9 =
      degreeTenNormalTwoFrontierBlock14 := by
  apply frontierStateLists_eq_of_sameB
  rfl

theorem degreeTen_normalTwo_frontier_suffix_cons_0 :
    degreeTenNormalTwoPairedRootSuffix 0 =
      degreeTenNormalTwoPairedRootBranch 1 ++
        degreeTenNormalTwoPairedRootSuffix 1 := by rfl

theorem degreeTen_normalTwo_frontier_suffix_cons_1 :
    degreeTenNormalTwoPairedRootSuffix 1 =
      degreeTenNormalTwoPairedRootBranch 2 ++
        degreeTenNormalTwoPairedRootSuffix 2 := by rfl

theorem degreeTen_normalTwo_frontier_suffix_cons_2 :
    degreeTenNormalTwoPairedRootSuffix 2 =
      degreeTenNormalTwoPairedRootBranch 3 ++
        degreeTenNormalTwoPairedRootSuffix 3 := by rfl

theorem degreeTen_normalTwo_frontier_suffix_cons_3 :
    degreeTenNormalTwoPairedRootSuffix 3 =
      degreeTenNormalTwoPairedRootBranch 4 ++
        degreeTenNormalTwoPairedRootSuffix 4 := by rfl

theorem degreeTen_normalTwo_frontier_suffix_cons_4 :
    degreeTenNormalTwoPairedRootSuffix 4 =
      degreeTenNormalTwoPairedRootBranch 5 ++
        degreeTenNormalTwoPairedRootSuffix 5 := by rfl

theorem degreeTen_normalTwo_frontier_suffix_cons_5 :
    degreeTenNormalTwoPairedRootSuffix 5 =
      degreeTenNormalTwoPairedRootBranch 6 ++
        degreeTenNormalTwoPairedRootSuffix 6 := by rfl

theorem degreeTen_normalTwo_frontier_suffix_cons_6 :
    degreeTenNormalTwoPairedRootSuffix 6 =
      degreeTenNormalTwoPairedRootBranch 7 ++
        degreeTenNormalTwoPairedRootSuffix 7 := by rfl

theorem degreeTen_normalTwo_frontier_suffix_cons_7 :
    degreeTenNormalTwoPairedRootSuffix 7 =
      degreeTenNormalTwoPairedRootBranch 8 ++
        degreeTenNormalTwoPairedRootSuffix 8 := by rfl

theorem degreeTen_normalTwo_frontier_suffix_cons_8 :
    degreeTenNormalTwoPairedRootSuffix 8 =
      degreeTenNormalTwoPairedRootBranch 9 ++
        degreeTenNormalTwoPairedRootSuffix 9 := by rfl

theorem degreeTen_normalTwo_frontier_suffix_9 :
    degreeTenNormalTwoPairedRootSuffix 9 = [] := by rfl

theorem degreeTen_normalTwo_frontierBlocks_cover :
    (List.ofFn degreeTenNormalTwoFrontierBlocks).flatten =
      compatibleInvolutionFrontierStates 10 normalTenTwo := by
  change
    ([degreeTenNormalTwoFrontierBlock00,
      degreeTenNormalTwoFrontierBlock01,
      degreeTenNormalTwoFrontierBlock02,
      degreeTenNormalTwoFrontierBlock03,
      degreeTenNormalTwoFrontierBlock04,
      degreeTenNormalTwoFrontierBlock05,
      degreeTenNormalTwoFrontierBlock06,
      degreeTenNormalTwoFrontierBlock07,
      degreeTenNormalTwoFrontierBlock08,
      degreeTenNormalTwoFrontierBlock09,
      degreeTenNormalTwoFrontierBlock10,
      degreeTenNormalTwoFrontierBlock11,
      degreeTenNormalTwoFrontierBlock12,
      degreeTenNormalTwoFrontierBlock13,
      degreeTenNormalTwoFrontierBlock14] :
        List (List (InvolutionFrontierState 10))).flatten = _
  rw [← degreeTen_normalTwo_frontier_block_data_00,
    ← degreeTen_normalTwo_frontier_block_data_01,
    ← degreeTen_normalTwo_frontier_block_data_02,
    ← degreeTen_normalTwo_frontier_block_data_03,
    ← degreeTen_normalTwo_frontier_block_data_04,
    ← degreeTen_normalTwo_frontier_block_data_05,
    ← degreeTen_normalTwo_frontier_block_data_06,
    ← degreeTen_normalTwo_frontier_block_data_07,
    ← degreeTen_normalTwo_frontier_block_data_08,
    ← degreeTen_normalTwo_frontier_block_data_09,
    ← degreeTen_normalTwo_frontier_block_data_10,
    ← degreeTen_normalTwo_frontier_block_data_11,
    ← degreeTen_normalTwo_frontier_block_data_12,
    ← degreeTen_normalTwo_frontier_block_data_13,
    ← degreeTen_normalTwo_frontier_block_data_14]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  rw [← List.append_assoc,
    List.take_append_drop]
  simp only [List.append_assoc]
  have hone (tail : List (InvolutionFrontierState 10)) :
      degreeTenNormalTwoSecondBranch 1 6 ++
          (degreeTenNormalTwoSecondBranch 1 7 ++
            (degreeTenNormalTwoSecondBranch 1 8 ++
              (degreeTenNormalTwoSecondBranch 1 9 ++ tail))) =
        degreeTenNormalTwoPairedRootBranch 1 ++ tail := by
    calc
      _ = (degreeTenNormalTwoSecondBranch 1 6 ++
          degreeTenNormalTwoSecondBranch 1 7 ++
          degreeTenNormalTwoSecondBranch 1 8 ++
          degreeTenNormalTwoSecondBranch 1 9) ++ tail := by
            simp only [List.append_assoc]
      _ = degreeTenNormalTwoPairedRootBranch 1 ++ tail := by
            rw [← degreeTen_normalTwo_frontier_pairedRoot_one_cover]
  have htwo (tail : List (InvolutionFrontierState 10)) :
      degreeTenNormalTwoSecondBranch 2 6 ++
          (degreeTenNormalTwoSecondBranch 2 7 ++
            (degreeTenNormalTwoSecondBranch 2 8 ++
              (degreeTenNormalTwoSecondBranch 2 9 ++ tail))) =
        degreeTenNormalTwoPairedRootBranch 2 ++ tail := by
    calc
      _ = (degreeTenNormalTwoSecondBranch 2 6 ++
          degreeTenNormalTwoSecondBranch 2 7 ++
          degreeTenNormalTwoSecondBranch 2 8 ++
          degreeTenNormalTwoSecondBranch 2 9) ++ tail := by
            simp only [List.append_assoc]
      _ = degreeTenNormalTwoPairedRootBranch 2 ++ tail := by
            rw [← degreeTen_normalTwo_frontier_pairedRoot_two_cover]
  rw [hone, htwo]
  rw [degreeTen_normalTwo_frontier_root_cover]
  rw [degreeTen_normalTwo_frontier_suffix_cons_0,
    degreeTen_normalTwo_frontier_suffix_cons_1,
    degreeTen_normalTwo_frontier_suffix_cons_2,
    degreeTen_normalTwo_frontier_suffix_cons_3,
    degreeTen_normalTwo_frontier_suffix_cons_4,
    degreeTen_normalTwo_frontier_suffix_cons_5,
    degreeTen_normalTwo_frontier_suffix_cons_6,
    degreeTen_normalTwo_frontier_suffix_cons_7,
    degreeTen_normalTwo_frontier_suffix_cons_8,
    degreeTen_normalTwo_frontier_suffix_9]
  simp only [List.append_assoc, List.append_nil]

end

end Submission.Section7LowIndexSearch
