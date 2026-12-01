module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Bases adapted to filtrations with unit jumps

A finite filtration of a vector space whose successive dimension jumps are at most one has a basis with pairwise distinct filtration levels (`exists_basis_distinct_filtration_levels`).
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT
open Submodule Module
open scoped Classical
variable {k M : Type*} [Field k] [AddCommGroup M] [Module k M] [FiniteDimensional k M]

/-- A new vector spans a dimension jump of at most one. -/
theorem submodule_eq_sup_span_of_finrank_le {U V : Submodule k M}
    (hUV : U≤ V) (hdim : Module.finrank k V≤ Module.finrank k U+1)
    {x : M} (hx : x∈V) (hxU : x∉U) : U⊔Submodule.span k {x}=V := by
  apply Submodule.eq_of_le_of_finrank_le
  · exact sup_le hUV ((Submodule.span_singleton_le_iff_mem x V).mpr hx)
  · rw [Submodule.finrank_sup_span_singleton hxU]
    exact hdim

/-- A finite filtration with jumps of dimension at most one has a basis with distinct entry levels. -/
theorem exists_basis_distinct_filtration_levels (V : ℕ → Submodule k M) (n : ℕ)
    (hzero : V 0=⊥) (htop : V n=⊤)
    (hmono : ∀ j< n, V j≤ V (j+1))
    (hdim : ∀ j< n, Module.finrank k (V (j+1))≤ Module.finrank k (V j)+1) :
    ∃ (b : Module.Basis (Fin (Module.finrank k M)) k M)
      (level : Fin (Module.finrank k M) → Fin n), Function.Injective level ∧
        ∀ i, b i∈V ((level i).val+1) ∧ b i∉V (level i).val := by
  classical
  have hex (j : Fin n) : ∃ x : M, V j.val≠V (j.val+1) → x∈V (j.val+1) ∧ x∉V j.val := by
    by_cases h : V j.val=V (j.val+1)
    · exact ⟨0,fun hh => (hh h).elim⟩
    · have hnot : ¬V (j.val+1)≤ V j.val := fun hh => h (le_antisymm (hmono _ j.isLt) hh)
      obtain ⟨x,hx,hxn⟩ := SetLike.not_le_iff_exists.mp hnot
      exact ⟨x,fun _ => ⟨hx,hxn⟩⟩
  choose g hg using hex
  let S : Set M := {x | ∃ j : Fin n, V j.val≠V (j.val+1) ∧ g j=x}
  have hspan : ∀ j≤ n, V j≤ Submodule.span k S := by
    intro j hj
    induction j with
    | zero => rw [hzero]; exact bot_le
    | succ j ih =>
      have hjn : j< n := by omega
      have ih := ih (by omega)
      by_cases he : V j=V (j+1)
      · simpa only [←he] using ih
      · let t : Fin n := ⟨j,hjn⟩
        have ht := hg t he
        rw [←submodule_eq_sup_span_of_finrank_le (hmono j hjn) (hdim j hjn) ht.1 ht.2]
        exact sup_le ih (Submodule.span_le.mpr (by
          intro x hx
          have hxe : x=g t := Set.mem_singleton_iff.mp hx
          subst x
          exact Submodule.subset_span ⟨t,he,rfl⟩))
  have hs : ⊤≤ Submodule.span k S := by rw [←htop]; exact hspan n le_rfl
  let b₀ := Module.Basis.ofSpan hs
  let := FiniteDimensional.fintypeBasisIndex b₀
  let e := Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b₀).symm
  let b : Module.Basis (Fin (Module.finrank k M)) k M := b₀.reindex e
  have hb (i : Fin (Module.finrank k M)) : b i∈S := by
    exact Module.Basis.ofSpan_subset hs ⟨e.symm i,(b₀.reindex_apply e i).symm⟩
  choose level hlevel using hb
  refine ⟨b,level,?_,?_⟩
  · intro i j hij
    apply b.injective
    exact (hlevel i).2.symm.trans ((congrArg g hij).trans (hlevel j).2)
  · intro i
    rw [←(hlevel i).2]
    exact hg (level i) (hlevel i).1

end ChowlaAndTwinPrimeOverFqT
