module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.Top.Dim

set_option maxSynthPendingDepth 3

/-!
# Hartshorne's chain characterisation, direction (⇒)
-/

@[expose] public noncomputable section

open Order TopologicalSpace

namespace KLOS.Bertini

theorem nonempty_and_dim_of_connected {X : Type*} [TopologicalSpace X] (c : ℕ)
    (h : ∀ T : Set X, IsClosed T → topologicalKrullDim T < (c : WithBot ℕ∞) →
      ConnectedSpace ((Tᶜ : Set X))) :
    Nonempty X ∧ (c : WithBot ℕ∞) ≤ topologicalKrullDim X := by
  constructor
  · have := h ∅ isClosed_empty (by
      rw [topologicalKrullDim_empty]; exact WithBot.bot_lt_coe _)
    have hn : Nonempty ((∅ᶜ : Set X)) := this.toNonempty
    obtain ⟨⟨x, _⟩⟩ := hn
    exact ⟨x⟩
  · by_contra hlt
    rw [not_le] at hlt
    have := h Set.univ isClosed_univ (by rwa [topologicalKrullDim_univ])
    have hn : Nonempty (((Set.univ : Set X)ᶜ : Set X)) := this.toNonempty
    obtain ⟨⟨x, hx⟩⟩ := hn
    simp at hx

theorem chain_of_connected {X : Type*} [TopologicalSpace X] [NoetherianSpace X] (c : ℕ)
    (h : ∀ T : Set X, IsClosed T → topologicalKrullDim T < (c : WithBot ℕ∞) →
      ConnectedSpace ((Tᶜ : Set X)))
    (C₁ : Set X) (hC₁ : C₁ ∈ irreducibleComponents X)
    (C₂ : Set X) (hC₂ : C₂ ∈ irreducibleComponents X) :
    Relation.ReflTransGen
      (fun A B : Set X => A ∈ irreducibleComponents X ∧ B ∈ irreducibleComponents X ∧
        (c : WithBot ℕ∞) ≤ topologicalKrullDim (A ∩ B : Set X)) C₁ C₂ := by
  set R := (fun A B : Set X => A ∈ irreducibleComponents X ∧ B ∈ irreducibleComponents X ∧
        (c : WithBot ℕ∞) ≤ topologicalKrullDim (A ∩ B : Set X)) with hR
  have hfin : (irreducibleComponents X).Finite := NoetherianSpace.finite_irreducibleComponents
  set S : Set (Set X) := {C | C ∈ irreducibleComponents X ∧ Relation.ReflTransGen R C₁ C} with hS
  set N : Set (Set X) := {C | C ∈ irreducibleComponents X ∧ ¬ Relation.ReflTransGen R C₁ C}
    with hN
  have hSfin : S.Finite := hfin.subset fun C hC => hC.1
  have hNfin : N.Finite := hfin.subset fun C hC => hC.1
  have hSsub : S ⊆ irreducibleComponents X := fun C hC => hC.1
  have hNsub : N ⊆ irreducibleComponents X := fun C hC => hC.1
  have hU₁ : IsClosed (⋃₀ S) :=
    hSfin.isClosed_sUnion fun C hC => isClosed_of_mem_irreducibleComponents C hC.1
  have hU₂ : IsClosed (⋃₀ N) :=
    hNfin.isClosed_sUnion fun C hC => isClosed_of_mem_irreducibleComponents C hC.1
  have hcov : ∀ x : X, x ∈ ⋃₀ S ∨ x ∈ ⋃₀ N := by
    intro x
    obtain ⟨C, hC, hxC⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible {x}
      isIrreducible_singleton
    by_cases hr : Relation.ReflTransGen R C₁ C
    · exact Or.inl ⟨C, ⟨hC, hr⟩, hxC rfl⟩
    · exact Or.inr ⟨C, ⟨hC, hr⟩, hxC rfl⟩
  set T : Set X := (⋃₀ S) ∩ (⋃₀ N) with hT
  have hTc : IsClosed T := hU₁.inter hU₂
  have hTd : topologicalKrullDim T < (c : WithBot ℕ∞) := by
    haveI : Finite S := hSfin.to_subtype
    haveI : Finite N := hNfin.to_subtype
    haveI := Fintype.ofFinite (S × N)
    let A : S × N → Set X := fun p => (p.1 : Set X) ∩ p.2
    have hAc : ∀ p, IsClosed (A p) := fun p =>
      (isClosed_of_mem_irreducibleComponents _ p.1.2.1).inter
        (isClosed_of_mem_irreducibleComponents _ p.2.2.1)
    have hAd : ∀ p, topologicalKrullDim (A p) < (c : WithBot ℕ∞) := by
      intro p
      by_contra hge
      rw [not_lt] at hge
      exact p.2.2.2 (p.1.2.2.tail ⟨p.1.2.1, p.2.2.1, hge⟩)
    have hbot : (⊥ : WithBot ℕ∞) < (c : WithBot ℕ∞) := WithBot.bot_lt_coe _
    have hsup : (Finset.univ.sup fun p => topologicalKrullDim (A p)) < (c : WithBot ℕ∞) :=
      (Finset.sup_lt_iff hbot).mpr fun p _ => hAd p
    have hW := topologicalKrullDim_iUnion_le A hAc _ fun p =>
      Finset.le_sup (f := fun p => topologicalKrullDim (A p)) (Finset.mem_univ p)
    have hTW : T ⊆ ⋃ p, A p := by
      rintro x ⟨⟨C, hC, hxC⟩, ⟨D, hD, hxD⟩⟩
      exact Set.mem_iUnion.mpr ⟨(⟨C, hC⟩, ⟨D, hD⟩), hxC, hxD⟩
    exact lt_of_le_of_lt ((topologicalKrullDim_mono hTW).trans hW) hsup
  have hconn := h T hTc hTd
  have hpc : IsPreconnected (Tᶜ : Set X) := isPreconnected_iff_preconnectedSpace.mpr hconn.toPreconnectedSpace
  have hsubU : (Tᶜ : Set X) ⊆ (⋃₀ N)ᶜ ∪ (⋃₀ S)ᶜ := by
    intro x hx
    by_contra hcon
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hcon
    exact hx ⟨hcon.2, hcon.1⟩
  have hdisj : ∀ x, x ∈ (⋃₀ N)ᶜ → x ∈ (⋃₀ S)ᶜ → False := fun x h1 h2 =>
    (hcov x).elim h2 h1
  by_cases hA : (Tᶜ ∩ (⋃₀ N)ᶜ).Nonempty
  · by_cases hB : (Tᶜ ∩ (⋃₀ S)ᶜ).Nonempty
    · obtain ⟨w, _, h1, h2⟩ := hpc _ _ hU₂.isOpen_compl hU₁.isOpen_compl hsubU hA hB
      exact (hdisj w h1 h2).elim
    · -- everything outside `T` lies in `⋃₀ S`, hence `X = ⋃₀ S`
      have hall : ∀ x, x ∈ ⋃₀ S := by
        intro x
        by_cases hx : x ∈ T
        · exact hx.1
        · by_contra hxS
          exact hB ⟨x, hx, hxS⟩
      have : C₂ ⊆ ⋃₀ S := fun x _ => hall x
      exact (mem_of_subset_sUnion_irreducibleComponents C₂ hC₂ S hSfin hSsub this).2
  · have hall : ∀ x, x ∈ ⋃₀ N := by
      intro x
      by_cases hx : x ∈ T
      · exact hx.2
      · by_contra hxN
        exact hA ⟨x, hx, hxN⟩
    have : C₁ ⊆ ⋃₀ N := fun x _ => hall x
    exact ((mem_of_subset_sUnion_irreducibleComponents C₁ hC₁ N hNfin hNsub this).2
      Relation.ReflTransGen.refl).elim

end KLOS.Bertini

end
