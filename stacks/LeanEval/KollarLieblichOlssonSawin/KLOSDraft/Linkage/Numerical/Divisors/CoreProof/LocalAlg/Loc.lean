module

public import Mathlib.RingTheory.LocalProperties.Basic
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.RingTheory.Length
public import StacksFrontier.AlgebraicGeometry.Chow.CalculationMultiplicities.Multiplication

set_option maxSynthPendingDepth 3

/-!
# Localization of `R ⧸ J` at a prime, as a quotient of the localized ring
-/

@[expose] public noncomputable section

namespace KLOS.CoreProof

open Submodule in
/-- `(R ⧸ J)_P ≃ R_P ⧸ J R_P`. -/
def localizedQuotientIdealEquiv {R : Type*} [CommRing R] (J P : Ideal R) [P.IsPrime] :
    LocalizedModule P.primeCompl (R ⧸ J) ≃ₗ[Localization.AtPrime P]
      Localization.AtPrime P ⧸ J.map (algebraMap R (Localization.AtPrime P)) :=
  have := IsLocalization.linearMap_compatibleSMul P.primeCompl (Localization.AtPrime P)
    (Localization.AtPrime P) (Localization.AtPrime P)
  ((IsLocalizedModule.linearEquiv P.primeCompl
      (Submodule.toLocalizedQuotient' (Localization.AtPrime P) P.primeCompl
        (Algebra.linearMap R (Localization.AtPrime P)) J)
      (LocalizedModule.mkLinearMap P.primeCompl (R ⧸ J))).restrictScalars _).symm.trans
    (Submodule.quotEquivOfEq _ _ (Ideal.localized'_eq_map _ _ J))

end KLOS.CoreProof
end
