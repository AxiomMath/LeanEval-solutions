module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexTerminalFrontier

@[expose] public section

/-! Small reflection helpers for materialized finite frontier states. -/

namespace Submission.Section7LowIndexSearch

noncomputable section

def explicitSameFrontierStateB {n : ℕ}
    (s t : InvolutionFrontierState n) : Bool :=
  decide (s.fuel = t.fuel) &&
    decide (s.remaining = t.remaining) &&
    (List.finRange n).all fun i => decide (s.value i = t.value i)

def explicitSameFrontierStateListsB {n : ℕ} :
    List (InvolutionFrontierState n) →
      List (InvolutionFrontierState n) → Bool
  | [], [] => true
  | s :: ss, t :: ts =>
      explicitSameFrontierStateB s t && explicitSameFrontierStateListsB ss ts
  | _, _ => false

theorem frontierState_eq_of_explicitSameB {n : ℕ}
    (s t : InvolutionFrontierState n)
    (h : explicitSameFrontierStateB s t = true) : s = t := by
  rw [explicitSameFrontierStateB, Bool.and_eq_true, Bool.and_eq_true] at h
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

theorem frontierStateLists_eq_of_explicitSameB {n : ℕ}
    (ss ts : List (InvolutionFrontierState n))
    (h : explicitSameFrontierStateListsB ss ts = true) : ss = ts := by
  induction ss generalizing ts with
  | nil => cases ts <;> simp [explicitSameFrontierStateListsB] at h ⊢
  | cons s ss ih =>
      cases ts with
      | nil => simp [explicitSameFrontierStateListsB] at h
      | cons t ts =>
          rw [explicitSameFrontierStateListsB, Bool.and_eq_true] at h
          rw [frontierState_eq_of_explicitSameB s t h.1, ih ts h.2]

def explicitSamePermB {n : ℕ}
    (s t : Equiv.Perm (Fin n)) : Bool :=
  (List.finRange n).all fun i => decide (s i = t i)

def explicitSamePermListsB {n : ℕ} :
    List (Equiv.Perm (Fin n)) →
      List (Equiv.Perm (Fin n)) → Bool
  | [], [] => true
  | s :: ss, t :: ts =>
      explicitSamePermB s t && explicitSamePermListsB ss ts
  | _, _ => false

theorem perm_eq_of_explicitSameB {n : ℕ}
    (s t : Equiv.Perm (Fin n))
    (h : explicitSamePermB s t = true) : s = t := by
  apply Equiv.ext
  intro i
  rw [explicitSamePermB, List.all_eq_true] at h
  exact of_decide_eq_true (h i (by simp))

theorem permLists_eq_of_explicitSameB {n : ℕ}
    (ss ts : List (Equiv.Perm (Fin n)))
    (h : explicitSamePermListsB ss ts = true) : ss = ts := by
  induction ss generalizing ts with
  | nil => cases ts <;> simp [explicitSamePermListsB] at h ⊢
  | cons s ss ih =>
      cases ts with
      | nil => simp [explicitSamePermListsB] at h
      | cons t ts =>
          rw [explicitSamePermListsB, Bool.and_eq_true] at h
          rw [perm_eq_of_explicitSameB s t h.1, ih ts h.2]

def explicitListBlock {α : Type*} (blockSize block : ℕ)
    (xs : List α) : List α :=
  (xs.drop (block * blockSize)).take blockSize

def explicitListTail {α : Type*} (blockSize blockCount : ℕ)
    (xs : List α) : List α :=
  xs.drop (blockCount * blockSize)

theorem explicitListBlocks_append_tail {α : Type*}
    (blockSize blockCount : ℕ) (xs : List α) :
    (List.ofFn fun i : Fin blockCount =>
      explicitListBlock blockSize i xs).flatten ++
        explicitListTail blockSize blockCount xs = xs := by
  simp only [explicitListBlock, explicitListTail]
  induction blockCount with
  | zero => simp
  | succ blockCount ih =>
      rw [List.ofFn_succ_last, List.flatten_append,
        List.flatten_singleton]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [List.append_assoc]
      have hsplit :
          (xs.drop (blockCount * blockSize)).take blockSize ++
            xs.drop (blockCount.succ * blockSize) =
              xs.drop (blockCount * blockSize) := by
        rw [Nat.succ_mul, ← List.drop_drop,
          List.take_append_drop]
      rw [hsplit]
      exact ih

end


end Submission.Section7LowIndexSearch
