module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeBasics.Birational
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.Pullback

set_option maxSynthPendingDepth 3

/-!
# Instances on the scheme-theoretic image of a closed subscheme under a proper morphism
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {k : Type u} [Field k]

theorem image_instances {X Xt Z : Scheme.{u}} {f : X ⟶ Spec (.of k)}
    {ft : Xt ⟶ Spec (.of k)} [IsProper f] [IsProper ft] (π : Xt ⟶ X) (hπ : π ≫ f = ft)
    (i : Z ⟶ Xt) [IsClosedImmersion i] [IsIntegral Z] :
    IsProper (i ≫ π) ∧ IsIntegral (i ≫ π).image ∧ IsProper (i ≫ π).toImage ∧
      IsDominant (i ≫ π).toImage := by
  haveI h1 : IsProper (i ≫ π) := isProper_comp_of_structureMap k ft f π hπ i
  have h2 : QuasiCompact (i ≫ π) := inferInstance
  haveI h3 : IsIntegral (i ≫ π).image := Stacks.Chow.isIntegral_image (i ≫ π)
  haveI h4 : IsProper (i ≫ π).toImage := Stacks.Chow.isProper_toImage (i ≫ π)
  exact ⟨h1, h3, h4, inferInstance⟩

instance isIntegral_image_comp {X Xt Z : Scheme.{u}} (π : Xt ⟶ X) [IsProper π] (i : Z ⟶ Xt)
    [IsClosedImmersion i] [IsIntegral Z] : IsIntegral (i ≫ π).image :=
  Stacks.Chow.isIntegral_image (i ≫ π)

instance isDominant_toImage_comp {X Xt Z : Scheme.{u}} (π : Xt ⟶ X) [IsProper π] (i : Z ⟶ Xt)
    [IsClosedImmersion i] [IsIntegral Z] : IsDominant (i ≫ π).toImage := inferInstance

end KLOS

end
