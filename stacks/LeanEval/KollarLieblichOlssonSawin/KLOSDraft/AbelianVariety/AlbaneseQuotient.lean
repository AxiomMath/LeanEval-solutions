module

public import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteLocallyFreeOfRank
public import StacksFrontier.AlgebraicGeometry.Properties.Normal
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.AlbaneseDescent
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.AlbaneseAlgebra
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.AlbaneseQuotientAux3

set_option maxSynthPendingDepth 3

/-!
# Descent of invariant morphisms along a finite locally free Galois quotient (node AV-E1)

`π : X ⟶ Y` finite locally free of rank `|G|` between integral schemes, `Y` normal, `G` acting
faithfully on `X` over `Y`.  Then every `G`-invariant morphism `Ψ : X ⟶ A` to a separated scheme
factors through `π`.

Plan (see `blueprint/B-AV-albanese.md`, E1): for an affine open `V ⊆ Y` inside a trivialising open
of the rank-`N` locally free `π_* O_X` put `R = Γ(V)`, `B = Γ(π⁻¹V)`; `G` acts on `B`, `B/R` is
integral, `R` is integrally closed and `[Frac B : Frac R] = N = |G|`, so `IsGaloisGroup G R B`
(`KLOS.AV.isGaloisGroup_of_card_eq_finrank_fractionRing`).  Hence `B^G = R` and `G` is transitive
on the primes of `B` above a prime of `R` (`Algebra.IsInvariant.exists_smul_of_under_eq`), which
yields the two hypotheses of `KLOS.AV.exists_comp_eq_of_local_descent`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.AV

/-- **Descent of a `G`-invariant morphism along the Galois quotient `π`.** -/
theorem exists_comp_eq_of_galois_quotient {X Y A : Scheme.{u}} (π : X ⟶ Y)
    [IsIntegral X] [IsIntegral Y] [IsNormal Y] [X.IsSeparated] [A.IsSeparated]
    (N : ℕ) [Stacks.Morphisms.IsFiniteLocallyFreeOfRank π N]
    (G : Type u) [Group G] [Finite G] (ρ : G →* End X) (hρπ : ∀ g, (ρ g).asHom ≫ π = π)
    (hfaith : ∀ g, (ρ g).asHom = 𝟙 X → g = 1) (hcard : Nat.card G = N)
    (Ψ : X ⟶ A) (hΨ : ∀ g, (ρ g).asHom ≫ Ψ = Ψ) :
    ∃ ψ : Y ⟶ A, π ≫ ψ = Ψ := by
  have hfl := Stacks.Morphisms.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree π N
  obtain ⟨hfin, hflat, -⟩ :=
    (Stacks.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation π).mp hfl
  have hrank : ∀ y, π.finrank y = N :=
    (Stacks.Morphisms.isFiniteLocallyFreeOfRank_iff_forall_finrank_eq π N).mp inferInstance
  have hsurj : Surjective π := by
    rw [← Scheme.Hom.one_le_finrank_iff_surjective]
    intro y
    rw [hrank, ← hcard]
    exact Nat.card_pos
  have hcl : IsClosedMap π := π.isClosedMap
  refine exists_comp_eq_of_local_descent π Ψ hcl (fun y => ⟨⊤, trivial, ?_⟩) ?_
  · intro V _ hV W hW Φ' hΦ'
    haveI : IsAffine (W : Scheme) := hW
    rcases isEmpty_or_nonempty V with hE | hne
    · have hE' : IsEmpty (π ⁻¹ᵁ V : Scheme) := ⟨fun x => hE.false ⟨π x.1, x.2⟩⟩
      haveI : IsEmpty (V : Scheme) := hE
      exact ⟨(isInitialOfIsEmpty (X := (V : Scheme))).to _,
        (isInitialOfIsEmpty (X := (π ⁻¹ᵁ V : Scheme))).hom_ext _ _⟩
    · obtain ⟨hfac, -⟩ := local_data π ρ N hρπ hfaith hcard V hV
      refine hfac Φ' fun γ => ?_
      rw [← cancel_mono (Scheme.Opens.ι W), Category.assoc, hΦ',
        reassoc_of% restrictEnd_ι, hΨ]
  · intro x x' h
    obtain ⟨V, hV, hxV, -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens)
      (show π x ∈ (⊤ : Y.Opens) from trivial)
    haveI : Nonempty V := ⟨⟨π x, hxV⟩⟩
    have hx'V : π x' ∈ V := h ▸ hxV
    have hxV' : x ∈ π ⁻¹ᵁ V := hxV
    have hx'V' : x' ∈ π ⁻¹ᵁ V := hx'V
    obtain ⟨-, htrans⟩ := local_data π ρ N hρπ hfaith hcard V hV
    have hp : ∀ p : (π ⁻¹ᵁ V : Scheme), Scheme.Opens.ι V ((π ∣_ V) p) = π ((π ⁻¹ᵁ V).ι p) := fun p => by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, morphismRestrict_ι]
    obtain ⟨γ, hγ⟩ := htrans ⟨x, hxV'⟩ ⟨x', hx'V'⟩ (by
      apply (Scheme.Opens.ι V).isOpenEmbedding.injective
      exact (hp ⟨x, hxV'⟩).trans (h.trans (hp ⟨x', hx'V'⟩).symm))
    have h2 : (ρ γ).asHom x = x' := by
      have e := congrArg (fun φ => φ (⟨x, hxV'⟩ : (π ⁻¹ᵁ V : Scheme)))
        (restrictEnd_ι ρ (π ⁻¹ᵁ V) (preimage_stable π ρ hρπ V) γ)
      simp only [Scheme.Hom.comp_apply] at e
      exact e.symm.trans (congrArg (π ⁻¹ᵁ V).ι hγ)
    rw [← h2, ← Scheme.Hom.comp_apply, hΨ]

end KLOS.AV

end
