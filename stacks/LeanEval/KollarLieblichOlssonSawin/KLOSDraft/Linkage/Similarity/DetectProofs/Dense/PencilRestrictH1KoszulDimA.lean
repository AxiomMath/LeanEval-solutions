module

public import StacksFrontier.AlgebraicGeometry.Groupoids.Slicing.AffineIdealStalk
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.RingTheory.KrullDimension.Basic

set_option maxSynthPendingDepth 3

/-!
# The stalk of a closed immersion modulo the stalk of its kernel
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS.Lsim.Dense

theorem ringKrullDim_quotient_stalk_eq {X Zs : Scheme.{u}} (ι : Zs ⟶ X) [IsClosedImmersion ι]
    (z : Zs) {W : X.Opens} (hW : IsAffineOpen W) (hxW : ι z ∈ W) :
    ringKrullDim (X.presheaf.stalk (ι z) ⧸
        Ideal.map (X.presheaf.germ W (ι z) hxW).hom (RingHom.ker (ι.app W).hom)) =
      ringKrullDim (Zs.presheaf.stalk z) :=
  ringKrullDim_eq_of_ringEquiv
    (quotientStalkEquivStalkOfSurjectiveApp ι hW (hW.preimage ι) (ι.app_surjective W hW) hxW)

end KLOS.Lsim.Dense

end
