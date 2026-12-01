module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.Embed
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.Assembly
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.PN.ConeLocal
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.TopTransfer

set_option maxSynthPendingDepth 3

/-!
# Gluing: the final deduction of `hartshorne_ample_section`

From the embedding `Y ≃ₜ V₊(J)` (`Embed.exists_embedding`) the zero scheme of `s` is homeomorphic to
`V₊(J) ∩ V₊(ℓ) = V₊(J + (ℓ))`, and the projective-space theorem `connDim_hyperplane_section_aux`
applies.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample TopologicalSpace

universe u

namespace KLOS.Bertini.Hartshorne.Glue

attribute [local instance] MvPolynomial.gradedAlgebra

open PN KLOS.Bertini

/-- The support of the zero scheme goes to `V₊(J + (ℓ))` under the embedding. -/
theorem zeroScheme_homeo {K : Type u} [Field K] {Y : Scheme.{u}} (D : Y.IdealSheafData) {N : ℕ}
    (J : Ideal (S K N)) (ℓ : S K N) (e : Y ≃ₜ ↥(projZeroLocus K N J))
    (he : ∀ y : Y, y ∈ D.support ↔ (e y).1 ∈ projZeroLocus K N (Ideal.span {ℓ})) :
    Nonempty ((D.subscheme : Type u) ≃ₜ ↥(projZeroLocus K N (J ⊔ Ideal.span {ℓ}))) := by
  have h1 : (D.subscheme : Type u) ≃ₜ ↥(D.support : Set Y) :=
    (D.subschemeι.isClosedEmbedding.isEmbedding.toHomeomorph).trans
      (Homeomorph.setCongr (by rw [Scheme.IdealSheafData.range_subschemeι]))
  have h2 : ↥(D.support : Set Y) ≃ₜ ↥(e '' (D.support : Set Y)) := e.image _
  have h3 : ↥(e '' (D.support : Set Y)) ≃ₜ ↥(Subtype.val '' (e '' (D.support : Set Y))) :=
    Topology.IsEmbedding.subtypeVal.homeomorphImage _
  have h4 : Subtype.val '' (e '' (D.support : Set Y)) = projZeroLocus K N (J ⊔ Ideal.span {ℓ}) := by
    ext x
    have key : x ∈ projZeroLocus K N (J ⊔ Ideal.span {ℓ}) ↔
        x ∈ projZeroLocus K N J ∧ x ∈ projZeroLocus K N (Ideal.span {ℓ}) := by
      simp only [ProjectiveSpectrum.mem_zeroLocus]
      constructor
      · intro h
        exact ⟨fun a ha => h (Ideal.mem_sup_left ha), fun a ha => h (Ideal.mem_sup_right ha)⟩
      · rintro ⟨h1, h2⟩ a ha
        obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.1 ha
        exact add_mem (h1 hb) (h2 hc)
    rw [key]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨(e y).2, (he y).1 hy⟩
    · rintro ⟨hJx, hℓx⟩
      refine ⟨⟨x, hJx⟩, ⟨e.symm ⟨x, hJx⟩, ?_, by simp⟩, rfl⟩
      show e.symm ⟨x, hJx⟩ ∈ D.support
      rw [he]
      simpa using hℓx
  exact ⟨((h1.trans h2).trans h3).trans (Homeomorph.setCongr h4)⟩

section Monoidal

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive
  Stacks.SectionRingGeometric.schemeTensorRightAdditive

/-- **Hartshorne's connectedness theorem for ample sections**, final deduction. -/
theorem hartshorne_ample_section_of_embedding {K : Type u} [Field K] {Y : Scheme.{u}}
    (g : Y ⟶ Spec (.of K)) [IsProper g] {L : Y.Modules} [IsInvertibleModule Y L]
    (hL : Scheme.Modules.IsAmple Y L) (s : Γ(L, ⊤)) {m c : ℕ} (hm : 2 ≤ m) (hc : 1 ≤ c)
    (hequi : ∀ C ∈ irreducibleComponents Y, topologicalKrullDim C = m)
    (hZ : topologicalKrullDim (zeroSchemeOfSection Y L s).subscheme + 1 = m)
    (hY : IsConnectedInDim Y c) :
    IsConnectedInDim (zeroSchemeOfSection Y L s).subscheme (min (c - 1) (m - 2)) := by
  obtain ⟨N, J, ℓ, hJ, hJ1, hℓ, e, he⟩ := Embed.exists_embedding g hL s
  obtain ⟨e'⟩ := zeroScheme_homeo (zeroSchemeOfSection Y L s) J ℓ e he
  have hY' : TopConnDim (projZeroLocus K N J) c := TopConnDim.homeomorph e hY
  have hequi' : ∀ C ∈ irreducibleComponents (projZeroLocus K N J), topologicalKrullDim C = m :=
    homeo_forall_irreducibleComponents_dim e hequi
  have hZ' : topologicalKrullDim (projZeroLocus K N (J ⊔ Ideal.span {ℓ})) + 1 = m := by
    rw [← IsHomeomorph.topologicalKrullDim_eq _ e'.isHomeomorph]; exact hZ
  haveI : IsLocalRing (coneRing K N J) := coneRing_isLocalRing J hJ hJ1
  haveI : IsNoetherianRing (coneRing K N J) := coneRing_isNoetherianRing J hJ hJ1
  haveI : IsAdicComplete (IsLocalRing.maximalIdeal (coneRing K N J)) (coneRing K N J) := coneRing_isAdicComplete J hJ hJ1
  have := connDim_hyperplane_section_aux J ℓ hJ hJ1 hℓ hm hc hequi' hZ' hY'
  exact TopConnDim.homeomorph e'.symm this

end Monoidal

end KLOS.Bertini.Hartshorne.Glue

end
