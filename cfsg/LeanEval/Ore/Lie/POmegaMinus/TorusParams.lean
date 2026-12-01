module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Ring.Units
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Ring.Commute
public import Mathlib.Tactic.LinearCombination

/-!
# Choosing the parameters of the regular torus element
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Finset

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- Few squares lie in a small finset: some `s` has `s² ∉ F` when `2|F| < |Kˣ|`. -/
theorem exists_sq_not_mem (F : Finset Kˣ) (hF : 2 * F.card < Fintype.card Kˣ) :
    ∃ s : Kˣ, s ^ 2 ∉ F := by
  by_contra hcon
  push Not at hcon
  have h1 : (univ : Finset Kˣ).card ≤ 2 * ((univ : Finset Kˣ).image (fun s : Kˣ => s ^ 2)).card := by
    refine Finset.card_le_mul_card_image _ _ ?_
    intro a ha
    obtain ⟨s0, -, rfl⟩ := Finset.mem_image.1 ha
    refine (Finset.card_le_card (t := {s0, -s0}) ?_).trans (Finset.card_le_two)
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    have : (s : K) ^ 2 = (s0 : K) ^ 2 := by exact_mod_cast hs
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 this with h | h
    · left; exact Units.ext h
    · right; exact Units.ext (by simpa using h)
  have h2 : ((univ : Finset Kˣ).image (fun s : Kˣ => s ^ 2)) ⊆ F := by
    intro x hx
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hx
    exact hcon s
  have := Finset.card_le_card h2
  rw [Finset.card_univ] at h1
  omega

/-- A set of `k` squares, avoiding `±1` and containing no pair `x, x⁻¹`. -/
theorem exists_square_set (k : ℕ) (hk : 4 * k + 1 ≤ Fintype.card Kˣ) :
    ∃ T : Finset Kˣ, T.card = k ∧ (∀ x ∈ T, ∃ s : Kˣ, x = s ^ 2) ∧ (∀ x ∈ T, x ≠ 1 ∧ x ≠ -1) ∧
      ∀ x ∈ T, x⁻¹ ∉ T := by
  suffices h : ∀ j ≤ k, ∃ T : Finset Kˣ, T.card = j ∧ (∀ x ∈ T, ∃ s : Kˣ, x = s ^ 2) ∧
      (∀ x ∈ T, x ≠ 1 ∧ x ≠ -1) ∧ ∀ x ∈ T, x⁻¹ ∉ T from h k le_rfl
  intro j
  induction j with
  | zero => intro _; exact ⟨∅, by simp, by simp, by simp, by simp⟩
  | succ j ih =>
    intro hj
    obtain ⟨T, hc, hsq, hne, hinv⟩ := ih (by omega)
    let F : Finset Kˣ := insert 1 (insert (-1) (T ∪ T.image (fun x => x⁻¹)))
    have hF : F.card ≤ 2 + 2 * j := by
      calc F.card ≤ (insert (-1) (T ∪ T.image (fun x => x⁻¹))).card + 1 := Finset.card_insert_le _ _
        _ ≤ (T ∪ T.image (fun x => x⁻¹)).card + 1 + 1 := by
            have := Finset.card_insert_le (-1 : Kˣ) (T ∪ T.image (fun x => x⁻¹)); omega
        _ ≤ T.card + (T.image (fun x => x⁻¹)).card + 1 + 1 := by
            have := Finset.card_union_le T (T.image (fun x => x⁻¹)); omega
        _ ≤ 2 + 2 * j := by
            have := Finset.card_image_le (s := T) (f := fun x : Kˣ => x⁻¹); omega
    obtain ⟨s, hs⟩ := exists_sq_not_mem F (by omega)
    set x := s ^ 2 with hx
    have hx1 : x ≠ 1 := fun h => hs (by simp [F, h])
    have hxm : x ≠ -1 := fun h => hs (by simp [F, h])
    have hxT : x ∉ T := fun h => hs (by simp [F, h])
    have hxTi : ∀ y ∈ T, y⁻¹ ≠ x := fun y hy h => hs (by
      simp only [F, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
      exact Or.inr (Or.inr (Or.inr ⟨y, hy, h⟩)))
    have hxinv : x⁻¹ ≠ x := by
      intro h
      have h2 : x * x = 1 := by
        calc x * x = x⁻¹ * x := by rw [h]
          _ = 1 := inv_mul_cancel x
      have : (x : K) * x = 1 := by simpa using congrArg Units.val h2
      have h3 : ((x : K) - 1) * ((x : K) + 1) = 0 := by linear_combination this
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact hx1 (Units.ext (by simpa [sub_eq_zero] using h4))
      · exact hxm (Units.ext (by simpa [add_eq_zero_iff_eq_neg] using h4))
    refine ⟨insert x T, by rw [Finset.card_insert_of_notMem hxT, hc], ?_, ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact ⟨s, rfl⟩
      · exact hsq y hy
    · intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact ⟨hx1, hxm⟩
      · exact hne y hy
    · intro y hy hmem
      rcases Finset.mem_insert.1 hy with rfl | hy
      · rcases Finset.mem_insert.1 hmem with h | h
        · exact hxinv h
        · exact hxTi _ h rfl |>.elim
      · rcases Finset.mem_insert.1 hmem with h | h
        · exact hxTi y hy (by simpa using h)
        · exact hinv y hy h

end CFSG.LeanEval.Ore.OmegaMinus
