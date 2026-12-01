module

public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Basic

/-!
# Shapes of a permutation on `k` points

For any permutation `g` of a finite type with at least `k` points there are `k` distinct points
`y 0, …, y (k-1)` and a *shape* `π ∈ reach k` with `g (y i) = y (π i)` for `i < k - 1`.
-/

public section

namespace CFSG.LeanEval.Ore.Sporadic

open Equiv

@[expose] def extP (m : ℕ) (π : List ℕ) : List (List ℕ) :=
  (π ++ [m]) :: (((List.range m).filter (fun j => decide (j ∉ π))).map (π ++ [·]))

@[expose] def reach : ℕ → List (List ℕ)
  | 0 => [[]]
  | 1 => [[]]
  | m + 2 => (reach (m + 1)).flatMap (extP (m + 1))

theorem getD_app_l (π : List ℕ) (x i : ℕ) (h : i < π.length) :
    (π ++ [x]).getD i 0 = π.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_app_r (π : List ℕ) (x : ℕ) : (π ++ [x]).getD π.length 0 = x := by
  simp [List.getD_eq_getElem?_getD]

theorem getD_mem' (π : List ℕ) (i : ℕ) (h : i < π.length) : π.getD i 0 ∈ π := by
  simp [List.getD_eq_getElem?_getD, h]

theorem reach_succ {m : ℕ} (hm : 1 ≤ m) : reach (m + 1) = (reach m).flatMap (extP m) := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rfl

theorem exists_shape {α : Type*} [Fintype α] [DecidableEq α] (g : Perm α) (k : ℕ)
    (hkn : k ≤ Fintype.card α) :
    ∀ m, 1 ≤ m → m ≤ k → ∃ y : ℕ → α, (∀ i < m, ∀ j < m, y i = y j → i = j) ∧
      ∃ π ∈ reach m, π.length + 1 = m ∧ (∀ e ∈ π, e < m) ∧
        ∀ i, i < π.length → g (y i) = y (π.getD i 0) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro h1
    have : Nonempty α := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨a⟩ := this
    refine ⟨fun _ => a, fun i hi j hj _ => by omega, [], by simp [reach], rfl, by simp, ?_⟩
    intro i hi; simp at hi
  | succ m hm ih =>
    intro hmk
    obtain ⟨y, hyinj, π, hπ, hlen, hlt, hπy⟩ := ih (by omega)
    have hmcard : m < Fintype.card α := by omega
    set z := y (m - 1) with hz
    by_cases hex : ∃ j, j < m ∧ g z = y j
    · obtain ⟨j, hjm, hgj⟩ := hex
      have hnot : j ∉ π := by
        intro hj
        obtain ⟨i, hi, hij⟩ := List.getElem_of_mem hj
        have h1 := hπy i hi
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, hij] at h1
        simp only [Option.getD_some] at h1
        have h2 : y i = y (m - 1) := g.injective (by rw [h1, ← hz, hgj])
        have := hyinj i (by omega) (m - 1) (by omega) h2
        omega
      -- a fresh point
      have hfresh : ∃ w, ∀ i < m, w ≠ y i := by
        by_contra hcon
        push_neg at hcon
        have hsub : (Finset.univ : Finset α) ⊆ (Finset.range m).image y := by
          intro w _
          obtain ⟨i, hi, hwi⟩ := hcon w
          exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, hwi.symm⟩
        have := Finset.card_le_card hsub
        have h3 := Finset.card_image_le (s := Finset.range m) (f := y)
        simp at this h3
        omega
      obtain ⟨w, hw⟩ := hfresh
      refine ⟨Function.update y m w, ?_, π ++ [j], ?_, ?_, ?_, ?_⟩
      · intro i hi i' hi' h
        by_cases e1 : i = m <;> by_cases e2 : i' = m
        · omega
        · subst e1; rw [Function.update_self, Function.update_of_ne e2] at h
          exact absurd h (hw i' (by omega))
        · subst e2; rw [Function.update_self, Function.update_of_ne e1] at h
          exact absurd h.symm (hw i (by omega))
        · rw [Function.update_of_ne e1, Function.update_of_ne e2] at h
          exact hyinj i (by omega) i' (by omega) h
      · rw [reach_succ hm]
        simp only [List.mem_flatMap]
        refine ⟨π, hπ, ?_⟩
        simp only [extP, List.mem_cons, List.mem_map, List.mem_filter, List.mem_range]
        right
        exact ⟨j, ⟨hjm, by simpa using hnot⟩, rfl⟩
      · simp [hlen]
      · intro e he
        simp only [List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · have := hlt e he; omega
        · omega
      · intro i hi
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hi' : i < π.length
        · rw [getD_app_l _ _ _ hi']
          have := hπy i hi'
          have hi2 : i ≠ m := by omega
          rw [Function.update_of_ne hi2, this]
          have : π.getD i 0 ≠ m := by
            have := hlt (π.getD i 0) (getD_mem' _ _ hi')
            omega
          rw [Function.update_of_ne this]
        · have hieq : i = m - 1 := by omega
          have hil : i = π.length := by omega
          rw [hil, getD_app_r]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), (show π.length = m - 1 by omega), ← hz, hgj]
    · push_neg at hex
      refine ⟨Function.update y m (g z), ?_, π ++ [m], ?_, ?_, ?_, ?_⟩
      · intro i hi i' hi' h
        by_cases e1 : i = m <;> by_cases e2 : i' = m
        · omega
        · subst e1; rw [Function.update_self, Function.update_of_ne e2] at h
          exact absurd h (hex i' (by omega))
        · subst e2; rw [Function.update_self, Function.update_of_ne e1] at h
          exact absurd h.symm (hex i (by omega))
        · rw [Function.update_of_ne e1, Function.update_of_ne e2] at h
          exact hyinj i (by omega) i' (by omega) h
      · rw [reach_succ hm]
        simp only [List.mem_flatMap]
        exact ⟨π, hπ, by simp [extP]⟩
      · simp [hlen]
      · intro e he
        simp only [List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · have := hlt e he; omega
        · omega
      · intro i hi
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hi' : i < π.length
        · rw [getD_app_l _ _ _ hi']
          have := hπy i hi'
          have hi2 : i ≠ m := by omega
          rw [Function.update_of_ne hi2, this]
          have : π.getD i 0 ≠ m := by
            have := hlt (π.getD i 0) (getD_mem' _ _ hi')
            omega
          rw [Function.update_of_ne this]
        · have hieq : i = m - 1 := by omega
          have hil : i = π.length := by omega
          rw [hil, getD_app_r]
          rw [Function.update_of_ne (by omega), Function.update_self, (show π.length = m - 1 by omega), ← hz]

end CFSG.LeanEval.Ore.Sporadic
