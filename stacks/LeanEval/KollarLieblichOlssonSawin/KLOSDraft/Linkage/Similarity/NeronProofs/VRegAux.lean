module

public import StacksFrontier.AlgebraicGeometry.CurveLocalRing.Basic
public import StacksFrontier.AlgebraicGeometry.Curves.MulticrossSingularityCriterion
public import StacksFrontier.AlgebraicGeometry.Divisors.OrderOfVanishingInvertible
public import StacksFrontier.AlgebraicGeometry.Properties.Normal

set_option maxSynthPendingDepth 3

/-!
# Auxiliary lemmas for `VReg`: normal local rings of dimension `≤ 1` are regular
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order TopologicalSpace

universe u

namespace KLOS.Lsim

/-- A Noetherian local integrally closed domain of dimension `≤ 1` is regular. -/
theorem isRegularLocalRing_of_isIntegrallyClosed_of_ringKrullDim_le_one (A : Type*) [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A] [IsDomain A] [IsIntegrallyClosed A]
    (hle : ringKrullDim A ≤ (1 : WithBot ℕ∞)) : IsRegularLocalRing A := by
  by_contra hsing
  have hd := Stacks.Curves.ringKrullDim_eq_one_of_not_isRegularLocalRing A hle hsing
  have H := isDiscreteValuationRing_tfae_of_ringKrullDim_eq_one A hd
  exact hsing ((H.out 1 2).mpr (IsNormalRing.of_isIntegrallyClosed A))

/-- On a normal locally noetherian scheme, a point of codimension `≤ 1` has a regular stalk. -/
theorem isRegularLocalRing_stalk_of_codimension_le_one {X : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] (x : X) (hx : codimension (IrreducibleCloseds.closureSingleton x) ≤ 1) :
    IsRegularLocalRing (X.presheaf.stalk x) := by
  haveI := IsNormal.stalk_normal x
  apply isRegularLocalRing_of_isIntegrallyClosed_of_ringKrullDim_le_one
  rw [ringKrullDim_stalk_eq_coheight, coheight_eq_codimension_closureSingleton]
  exact_mod_cast hx

end KLOS.Lsim

end
