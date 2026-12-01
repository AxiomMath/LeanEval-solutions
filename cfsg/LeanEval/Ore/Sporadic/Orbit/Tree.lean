module

public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card

/-!
# Orbit lower bounds from spanning-tree certificates

If `Γ` is a list of elements of a group `H` acting on `X` and `L` lists `(t, q, e)` such that
each `t` is new, `q` is already reached, and `t = Γ[e] • q`, then the orbit of `p` has at least
`L.length + 1` points, hence `L.length + 1 ≤ |H|`.  Used for centraliser lower bounds.
-/

public section

namespace CFSG.LeanEval.Ore

variable {H X : Type*} [Group H] [MulAction H X] [DecidableEq X]

/-- the spanning-tree certificate: entries `(t, q, e)` with `q` reached, `t` new, `t = Γ[e] • q` -/
@[expose] def TreeOk (Γ : List H) : Finset X → List (X × X × ℕ) → Prop
  | _, [] => True
  | V, (t, q, e) :: r => q ∈ V ∧ t ∉ V ∧ (∃ h : e < Γ.length, t = Γ[e] • q) ∧
      TreeOk Γ (insert t V) r

/-- Every point added by a valid tree certificate is reached from `p` by an element of `C`. -/
theorem tree_reach (C : Subgroup H) (Γ : List H) (hΓ : ∀ g ∈ Γ, g ∈ C) (p : X) :
    ∀ (L : List (X × X × ℕ)) (V : Finset X), (∀ x ∈ V, ∃ h ∈ C, h • p = x) → TreeOk Γ V L →
      ∃ W : Finset X, W.card = V.card + L.length ∧ ∀ x ∈ W, ∃ h ∈ C, h • p = x
  | [], V, hV, _ => ⟨V, by simp, hV⟩
  | (t, q, e) :: r, V, hV, ⟨hq, ht, ⟨he, hte⟩, hr⟩ => by
    have hV' : ∀ x ∈ insert t V, ∃ h ∈ C, h • p = x := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · obtain ⟨h, hhC, hh⟩ := hV q hq
        exact ⟨Γ[e] * h, C.mul_mem (hΓ _ (List.getElem_mem he)) hhC,
          by rw [mul_smul, hh]; exact hte.symm⟩
      · exact hV x hx
    obtain ⟨W, hW, hWx⟩ := tree_reach C Γ hΓ p r (insert t V) hV' hr
    exact ⟨W, by rw [hW, Finset.card_insert_of_notMem ht]; simp only [List.length_cons]; omega, hWx⟩

/-- A spanning-tree certificate with generators in `C` bounds `|C|` from below. -/
theorem tree_le_card [Finite H] (C : Subgroup H) (Γ : List H) (hΓ : ∀ g ∈ Γ, g ∈ C) (p : X)
    (L : List (X × X × ℕ)) (h : TreeOk Γ {p} L) : L.length + 1 ≤ Nat.card C := by
  obtain ⟨W, hW, hWx⟩ := tree_reach C Γ hΓ p L {p}
    (fun x hx => ⟨1, C.one_mem, by simp at hx; simp [hx]⟩) h
  classical
  let f : W → C := fun x => ⟨Classical.choose (hWx x.1 x.2), (Classical.choose_spec (hWx x.1 x.2)).1⟩
  have hf : ∀ x : W, (f x : H) • p = x.1 := fun x => (Classical.choose_spec (hWx x.1 x.2)).2
  have hinj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    rw [← hf x, ← hf y, hxy]
  have := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at this
  simp only [Finset.card_singleton, List.length_cons] at hW
  omega

end CFSG.LeanEval.Ore
