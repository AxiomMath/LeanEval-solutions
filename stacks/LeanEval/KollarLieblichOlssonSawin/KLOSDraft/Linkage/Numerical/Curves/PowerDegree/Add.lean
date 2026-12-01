module

public import StacksFrontier.AlgebraicGeometry.Variety.Curve.DivisorDegreeTwist
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.Sum
public import StacksFrontier.AlgebraicGeometry.Divisors.InvertibleSheafSum

set_option maxSynthPendingDepth 3

/-!
# Additivity of the curve degree of effective Cartier divisors

On a proper scheme `Y` of dimension `≤ 1` over a field `k`, the degree of the invertible sheaf of
a product `D * D'` of effective Cartier divisors is the sum of the degrees. Used in the numerical
part of the KLOS linkage chain to compute degrees of power divisors.

## Main results
* `KLOS.invertibleCurveDegree_mul` : `deg 𝒪(D * D') = deg 𝒪(D) + deg 𝒪(D')`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS

variable {k : Type u} [Field k] {Y : Scheme.{u}} (g : Y ⟶ Spec (.of k)) [IsProper g]

theorem invertibleCurveDegree_mul (hdim : topologicalKrullDim Y ≤ 1) (D D' : Y.IdealSheafData)
    [hD : Stacks.Divisors.IsEffectiveCartierDivisor D]
    [hD' : Stacks.Divisors.IsEffectiveCartierDivisor D']
    [hDD : Stacks.Divisors.IsEffectiveCartierDivisor (D * D')] :
    invertibleCurveDegree k g hdim (Stacks.Divisors.modulesInvertibleSheaf (D * D')) =
      invertibleCurveDegree k g hdim (Stacks.Divisors.modulesInvertibleSheaf D) +
      invertibleCurveDegree k g hdim (Stacks.Divisors.modulesInvertibleSheaf D') := by
  haveI : SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2
      (Stacks.Divisors.sumSheaf D D') := Stacks.Divisors.isInvertible_sumSheaf D D'
  have e : Stacks.Divisors.sumSheaf D D' ≅
      Stacks.Divisors.modulesInvertibleSheaf (D * D') :=
    Stacks.Divisors.invertibleSheafSumIso D D'
  refine (invertibleCurveDegree_eq_of_iso k g hdim e).symm.trans ?_
  exact invertibleCurveDegree_tensorSheaf_eq_add k g hdim _ _

end KLOS

end
