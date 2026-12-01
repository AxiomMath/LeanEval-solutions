module

public import Mathlib.Topology.Constructible
public import Mathlib.Topology.Sober

set_option maxSynthPendingDepth 3

/-!
# N2: constructible sets are locally constant at generic points

Used for the "Chevalley + density" argument of N2.5/N2.6.
-/

@[expose] public section

open Topology Set

namespace KLOS.Chow.N2

variable {α : Type*} [TopologicalSpace α]

/-- A constructible set is, near any point `θ`, either all of `closure {θ}` or disjoint from it. -/
theorem germ_of_isConstructible {s : Set α} (hs : IsConstructible s) (θ : α) :
    (∃ O, IsOpen O ∧ θ ∈ O ∧ O ∩ closure {θ} ⊆ s) ∨
      (∃ O, IsOpen O ∧ θ ∈ O ∧ ∀ x, x ∈ O → x ∈ closure {θ} → x ∉ s) := by
  induction hs using IsConstructible.empty_union_induction with
  | open_retrocompact U hU _ =>
    by_cases hθ : θ ∈ U
    · exact Or.inl ⟨U, hU, hθ, inter_subset_left⟩
    · refine Or.inr ⟨univ, isOpen_univ, trivial, ?_⟩
      intro x _ hx hxU
      obtain ⟨y, hyU, hy⟩ := (mem_closure_iff.1 hx) U hU hxU
      rw [mem_singleton_iff.1 hy] at hyU
      exact hθ hyU
  | union s hs t ht ihs iht =>
    rcases ihs with ⟨O, hO, hθ, hsub⟩ | ⟨O, hO, hθ, hdis⟩
    · exact Or.inl ⟨O, hO, hθ, hsub.trans subset_union_left⟩
    · rcases iht with ⟨O', hO', hθ', hsub'⟩ | ⟨O', hO', hθ', hdis'⟩
      · exact Or.inl ⟨O', hO', hθ', hsub'.trans subset_union_right⟩
      · refine Or.inr ⟨O ∩ O', hO.inter hO', ⟨hθ, hθ'⟩, ?_⟩
        rintro x ⟨hxO, hxO'⟩ hxc (hxs | hxt)
        · exact hdis x hxO hxc hxs
        · exact hdis' x hxO' hxc hxt
  | compl s hs ih =>
    rcases ih with ⟨O, hO, hθ, hsub⟩ | ⟨O, hO, hθ, hdis⟩
    · exact Or.inr ⟨O, hO, hθ, fun x hxO hxc hxs => hxs (hsub ⟨hxO, hxc⟩)⟩
    · exact Or.inl ⟨O, hO, hθ, fun x ⟨hxO, hxc⟩ hxs => hdis x hxO hxc hxs⟩

/-- A constructible set dense in `closure {θ}` and contained in it contains a neighbourhood of `θ`
in `closure {θ}`. -/
theorem exists_open_of_isConstructible {s : Set α} (hs : IsConstructible s)
    (θ : α) (hsub : s ⊆ closure {θ}) (hdense : θ ∈ closure s) :
    ∃ O, IsOpen O ∧ θ ∈ O ∧ O ∩ closure {θ} ⊆ s := by
  rcases germ_of_isConstructible hs θ with h | ⟨O, hO, hθ, hdis⟩
  · exact h
  · exfalso
    obtain ⟨y, hyO, hys⟩ := mem_closure_iff.1 hdense O hO hθ
    exact hdis y hyO (hsub hys) hys

end KLOS.Chow.N2
