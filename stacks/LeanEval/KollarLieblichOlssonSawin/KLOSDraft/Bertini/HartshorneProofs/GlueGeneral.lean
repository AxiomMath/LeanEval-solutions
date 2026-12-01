module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.Glue
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.General

set_option maxSynthPendingDepth 3

/-!
# Gluing: the general form of Hartshorne's connectedness theorem for ample sections

Same as `Glue.hartshorne_ample_section_of_embedding` but without the equidimensionality of `Y` and
the dimension condition `dim Z(s) + 1 = dim Y`: only `dim Z(s) ≥ e + 1` is assumed and the
conclusion is connectedness in dimension `min (c - 1) e`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample TopologicalSpace

universe u

namespace KLOS.Bertini.Hartshorne.Glue

attribute [local instance] MvPolynomial.gradedAlgebra

open PN KLOS.Bertini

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

/-- **Hartshorne's connectedness theorem for ample sections, general form**, final deduction. -/
theorem hartshorne_ample_section_general_of_embedding {K : Type u} [Field K] {Y : Scheme.{u}}
    (g : Y ⟶ Spec (.of K)) [IsProper g] {L : Y.Modules} [IsInvertibleModule Y L]
    (hL : Scheme.Modules.IsAmple Y L) (s : Γ(L, ⊤)) {c e : ℕ} (hc : 1 ≤ c)
    (he : ((e + 1 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim (zeroSchemeOfSection Y L s).subscheme)
    (hY : IsConnectedInDim Y c) :
    IsConnectedInDim (zeroSchemeOfSection Y L s).subscheme (min (c - 1) e) := by
  obtain ⟨N, J, ℓ, hJ, hJ1, hℓ, e', he'⟩ := Embed.exists_embedding g hL s
  obtain ⟨e''⟩ := zeroScheme_homeo (zeroSchemeOfSection Y L s) J ℓ e' he'
  have hY' : TopConnDim (projZeroLocus K N J) c := TopConnDim.homeomorph e' hY
  have hZ' : ((e + 1 : ℕ) : WithBot ℕ∞) ≤
      topologicalKrullDim (projZeroLocus K N (J ⊔ Ideal.span {ℓ})) := by
    rw [← IsHomeomorph.topologicalKrullDim_eq _ e''.isHomeomorph]; exact he
  haveI : IsLocalRing (coneRing K N J) := coneRing_isLocalRing J hJ hJ1
  haveI : IsNoetherianRing (coneRing K N J) := coneRing_isNoetherianRing J hJ hJ1
  haveI : IsAdicComplete (IsLocalRing.maximalIdeal (coneRing K N J)) (coneRing K N J) :=
    coneRing_isAdicComplete J hJ hJ1
  have := connDim_hyperplane_section_gen J ℓ hJ hJ1 hℓ hc hZ' hY'
  exact TopConnDim.homeomorph e''.symm this

end Monoidal

end KLOS.Bertini.Hartshorne.Glue

end
