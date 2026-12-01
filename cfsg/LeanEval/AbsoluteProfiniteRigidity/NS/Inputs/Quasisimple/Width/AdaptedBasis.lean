module

public import Mathlib

/-!
# Adapted basis for a square-zero endomorphism (node `w-idx2`, step A)

`f ∘ f = 0` on a finite-dimensional space: there is a basis `v_a, w_a = f v_a, z_c` with `f z_c = 0`,
`f w_a = 0`.
-/

public section

namespace NikolovSegal.Quasisimple.Width

open Module LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem exists_adapted_basis_aux (f : V →ₗ[K] V) (hf : ∀ x, f (f x) = 0)
    (α : Type) [Fintype α] (hα : Fintype.card α = finrank K (range f)) :
    ∃ (z : ℕ) (b : Basis ((α ⊕ α) ⊕ Fin z) K V),
      (∀ a, f (b (.inl (.inl a))) = b (.inl (.inr a))) ∧ (∀ a, f (b (.inl (.inr a))) = 0) ∧
        ∀ c, f (b (.inr c)) = 0 := by
  classical
  have hfW : ∀ x ∈ range f, f x = 0 := by
    rintro _ ⟨x, rfl⟩; exact hf x
  have hWZ : range f ≤ ker f := fun x hx => hfW x hx
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl (range f)
  set T : Submodule K V := q ⊓ ker f with hT
  have hdisj : Disjoint (range f) T := hq.disjoint.mono_right inf_le_left
  have hsup : range f ⊔ T = ker f := by
    rw [hT, ← sup_inf_assoc_of_le q hWZ, hq.sup_eq_top, top_inf_eq]
  have hTZ : ∀ x ∈ T, f x = 0 := fun x hx => hx.2
  let bT := finBasis K T
  let t := finrank K T
  have hfin : finrank K (ker f) = finrank K (range f) + t := by
    have := Submodule.finrank_sup_add_finrank_inf_eq (range f) T
    rw [hdisj.eq_bot, hsup, finrank_bot] at this
    omega
  have hrn := finrank_range_add_finrank_ker f
  let bW : Basis α K (range f) := (finBasis K (range f)).reindex (Fintype.equivFinOfCardEq hα).symm
  choose v hv using (fun a => (bW a).2 : ∀ a, (bW a : V) ∈ range f)
  let F : (α ⊕ α) ⊕ Fin t → V :=
    Sum.elim (Sum.elim v (fun a => (bW a : V))) (fun c => ((bT c : T) : V))
  have hli : LinearIndependent K F := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, F] at hg
    have h1 := congrArg f hg
    simp only [map_add, map_sum, map_smul, map_zero, hv] at h1
    have h2 : ∀ a, f (bW a : V) = 0 := fun a => hfW _ (bW a).2
    have h3 : ∀ c, f ((bT c : T) : V) = 0 := fun c => hTZ _ (bT c).2
    simp only [h2, h3, smul_zero, Finset.sum_const_zero, add_zero] at h1
    have hg1 : ∀ a, g (.inl (.inl a)) = 0 := by
      have : LinearIndependent K (fun a => (bW a : range f)) := bW.linearIndependent
      rw [Fintype.linearIndependent_iff] at this
      refine this (fun a => g (.inl (.inl a))) ?_
      apply Subtype.ext
      simpa using h1
    simp only [hg1, zero_smul, Finset.sum_const_zero, zero_add] at hg
    have hxW : (∑ a, g (.inl (.inr a)) • (bW a : V)) ∈ range f :=
      Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (bW a).2
    have hyT : (∑ c, g (.inr c) • ((bT c : T) : V)) ∈ T :=
      Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (bT c).2
    have hx0 : (∑ a, g (.inl (.inr a)) • (bW a : V)) = 0 := by
      have : (∑ a, g (.inl (.inr a)) • (bW a : V)) ∈ range f ⊓ T := by
        refine ⟨hxW, ?_⟩
        have : (∑ a, g (.inl (.inr a)) • (bW a : V)) = -(∑ c, g (.inr c) • ((bT c : T) : V)) :=
          eq_neg_of_add_eq_zero_left hg
        rw [this]; exact T.neg_mem hyT
      rw [hdisj.eq_bot] at this
      simpa using this
    have hy0 : (∑ c, g (.inr c) • ((bT c : T) : V)) = 0 := by
      rw [hx0, zero_add] at hg; exact hg
    have hg2 : ∀ a, g (.inl (.inr a)) = 0 := by
      have : LinearIndependent K (fun a => (bW a : range f)) := bW.linearIndependent
      rw [Fintype.linearIndependent_iff] at this
      refine this (fun a => g (.inl (.inr a))) ?_
      apply Subtype.ext
      simpa using hx0
    have hg3 : ∀ c, g (.inr c) = 0 := by
      have : LinearIndependent K (fun c => (bT c : T)) := bT.linearIndependent
      rw [Fintype.linearIndependent_iff] at this
      refine this (fun c => g (.inr c)) ?_
      apply Subtype.ext
      simpa using hy0
    rintro ((a | a) | c)
    · exact hg1 a
    · exact hg2 a
    · exact hg3 c
  have hcard : Fintype.card ((α ⊕ α) ⊕ Fin t) = finrank K V := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  let b : Basis ((α ⊕ α) ⊕ Fin t) K V :=
    Basis.mk hli (by rw [hli.span_eq_top_of_card_eq_finrank' hcard])
  refine ⟨t, b, ?_, ?_, ?_⟩
  · intro a
    simp only [b, Basis.mk_apply, F, Sum.elim_inl]
    exact hv a
  · intro a
    simp only [b, Basis.mk_apply, F, Sum.elim_inl, Sum.elim_inr]
    exact hfW _ (bW a).2
  · intro c
    simp only [b, Basis.mk_apply, F, Sum.elim_inr]
    exact hTZ _ (bT c).2

end NikolovSegal.Quasisimple.Width
