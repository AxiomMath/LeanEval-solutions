module

public import StacksFrontier.AlgebraicGeometry.Chow.GysinConstruction.IntegralComponent
public import StacksFrontier.AlgebraicGeometry.Morphisms.Support.TestModuleStalk

set_option maxSynthPendingDepth 3

/-!
# The stalk of the integral component of a point is prime

For `z` a point of `X` and `w` in the closure of `z`, the ideal that the reduced closed subscheme
`closure {z}` cuts out in `𝒪_{X, w}` is prime, since the quotient is a stalk of an integral scheme.
-/

@[expose] public noncomputable section

open AlgebraicGeometry

universe u

namespace KLOS.Lift6410.SP

theorem isPrime_stalk_integralComponentAt {X : Scheme.{u}} (z w : X)
    (hw : w ∈ closure ({z} : Set X)) :
    (AlgebraicGeometry.IdealSheafData.stalk (Stacks.Chow.integralComponentAt z) w).IsPrime := by
  haveI := Stacks.Chow.isIntegral_integralComponentAt z
  set I := Stacks.Chow.integralComponentAt z with hI
  have hw' : w ∈ I.support := by
    have := Stacks.Chow.coe_support_integralComponentAt z
    rw [← hI] at this
    exact (this ▸ hw : w ∈ (I.support : Set X))
  let p : I.subscheme := ⟨w, hw'⟩
  have e := IdealSheafData.subschemeStalkQuotEquiv I p
  haveI : IsDomain (I.subscheme.presheaf.stalk p) := inferInstance
  haveI : IsDomain (X.presheaf.stalk w ⧸ IdealSheafData.stalk I w) :=
    (IdealSheafData.subschemeStalkQuotEquiv I p).toMulEquiv.isDomain _
  exact Ideal.Quotient.isDomain_iff_prime _ |>.1 inferInstance

end KLOS.Lift6410.SP

end
