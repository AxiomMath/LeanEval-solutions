module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.CoreProof.Defs
public import Mathlib.RingTheory.Length
public import StacksFrontier.AlgebraicGeometry.Chow.FibreCycles.StalkPrimes
public import StacksFrontier.RingTheory.Length.RingEquiv
public import Mathlib.RingTheory.Localization.AtPrime.Basic

set_option maxSynthPendingDepth 3

/-!
# The localization `𝒪_{X,x,q}` is the stalk at the generization `fromSpecStalk x q`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS.CoreProof.LocalFinrank

variable {X : Scheme.{u}}

/-- `ℓ_{R_q}(R_q / I_x R_q) = ℓ_{𝒪_{X,a}}(𝒪_{X,a} / I_a)` for `a = fromSpecStalk x q`
(`R = 𝒪_{X,x}`, `R_q = 𝒪_{X,a}`). -/
theorem length_localization_quotient_eq_stalk (I : X.IdealSheafData) (x : X)
    (q : PrimeSpectrum (X.presheaf.stalk x)) :
    Module.length (Localization.AtPrime q.asIdeal)
        (Localization.AtPrime q.asIdeal ⧸
          (IdealSheafData.stalk I x).map (algebraMap _ (Localization.AtPrime q.asIdeal))) =
      Module.length (X.presheaf.stalk (X.fromSpecStalk x q))
        (X.presheaf.stalk (X.fromSpecStalk x q) ⧸ IdealSheafData.stalk I (X.fromSpecStalk x q)) := by
  have h : X.fromSpecStalk x q ⤳ x := X.range_fromSpecStalk.subset ⟨q, rfl⟩
  let _ : Algebra (X.presheaf.stalk x) (X.presheaf.stalk (X.fromSpecStalk x q)) :=
    (X.presheaf.stalkSpecializes h).hom.toAlgebra
  have : IsLocalization.AtPrime (X.presheaf.stalk (X.fromSpecStalk x q)) q.asIdeal :=
    Stacks.Chow.isLocalization_stalk_of_specializes h q rfl
  let E := IsLocalization.algEquiv q.asIdeal.primeCompl (Localization.AtPrime q.asIdeal)
    (X.presheaf.stalk (X.fromSpecStalk x q))
  have hmapE : (IdealSheafData.stalk I x).map
        (algebraMap (X.presheaf.stalk x) (X.presheaf.stalk (X.fromSpecStalk x q))) =
      Ideal.map (E : Localization.AtPrime q.asIdeal →+* _)
        ((IdealSheafData.stalk I x).map
          (algebraMap (X.presheaf.stalk x) (Localization.AtPrime q.asIdeal))) := by
    rw [Ideal.map_map]
    congr 1
    exact (E.toAlgHom.comp_algebraMap).symm
  have hstalk := Stacks.Chow.idealStalk_eq_map_stalkSpecializes I h
  rw [hstalk, Module.quotient_length_eq_of_ringEquiv E.toRingEquiv]
  rw [show E.toRingEquiv.toRingHom = (E : _ →+* _) from rfl, ← hmapE]
  rfl

end KLOS.CoreProof.LocalFinrank

end
