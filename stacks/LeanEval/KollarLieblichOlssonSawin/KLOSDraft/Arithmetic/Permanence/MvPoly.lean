module

public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Algebra.CharP.Algebra
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Permanence.RingEquiv

set_option maxSynthPendingDepth 3

/-!
# `Frac (A[X]) ≃ RatFunc (Frac A)` and Hilbertianity of `ℚ(t₀, …, tₙ)`
-/

@[expose] public noncomputable section

open Polynomial

namespace KLOS

section FracPoly

variable (A : Type*) [CommRing A] [IsDomain A]

/-- The ring map `A[X] → RatFunc (Frac A)`. -/
def polyToRatFunc : A[X] →+* RatFunc (FractionRing A) :=
  (algebraMap (FractionRing A)[X] (RatFunc (FractionRing A))).comp
    (Polynomial.mapRingHom (algebraMap A (FractionRing A)))

theorem polyToRatFunc_injective : Function.Injective (polyToRatFunc A) :=
  (RatFunc.algebraMap_injective _).comp
    (Polynomial.map_injective _ (IsFractionRing.injective A (FractionRing A)))

theorem polyToRatFunc_isFractionRing :
    letI := (polyToRatFunc A).toAlgebra
    IsFractionRing A[X] (RatFunc (FractionRing A)) := by
  letI := (polyToRatFunc A).toAlgebra
  haveI : FaithfulSMul A[X] (RatFunc (FractionRing A)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (polyToRatFunc_injective A)
  refine IsFractionRing.of_field A[X] (RatFunc (FractionRing A)) fun z => ?_
  obtain ⟨b1, hb1m, hb1⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) (RatFunc.num z)
  obtain ⟨b2, hb2m, hb2⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) (RatFunc.denom z)
  refine ⟨C (b2 : A) * IsLocalization.integerNormalization (nonZeroDivisors A) (RatFunc.num z),
    C (b1 : A) * IsLocalization.integerNormalization (nonZeroDivisors A) (RatFunc.denom z), ?_⟩
  have e1 : polyToRatFunc A (C (b2 : A) * IsLocalization.integerNormalization (nonZeroDivisors A) (RatFunc.num z)) = algebraMap _ _ (C (algebraMap A (FractionRing A) (b2 : A)) * ((b1 : A) • RatFunc.num z)) := by
    simp [polyToRatFunc, hb1]
  have e2 : polyToRatFunc A (C (b1 : A) * IsLocalization.integerNormalization (nonZeroDivisors A) (RatFunc.denom z)) = algebraMap _ _ (C (algebraMap A (FractionRing A) (b1 : A)) * ((b2 : A) • RatFunc.denom z)) := by
    simp [polyToRatFunc, hb2]
  show z = polyToRatFunc A _ / polyToRatFunc A _
  rw [e1, e2]
  have s1 : C (algebraMap A (FractionRing A) (b2 : A)) * ((b1 : A) • RatFunc.num z) =
      C (algebraMap A (FractionRing A) (b1 : A) * algebraMap A (FractionRing A) (b2 : A)) *
        RatFunc.num z := by
    simp [Algebra.smul_def, mul_assoc, mul_comm, mul_left_comm]
  have s2 : C (algebraMap A (FractionRing A) (b1 : A)) * ((b2 : A) • RatFunc.denom z) =
      C (algebraMap A (FractionRing A) (b1 : A) * algebraMap A (FractionRing A) (b2 : A)) *
        RatFunc.denom z := by
    simp [Algebra.smul_def, mul_assoc, mul_comm, mul_left_comm]
  have hne : algebraMap A (FractionRing A) (b1 : A) * algebraMap A (FractionRing A) (b2 : A) ≠ 0 :=
    mul_ne_zero
      ((map_ne_zero_iff _ (IsFractionRing.injective A _)).mpr (nonZeroDivisors.ne_zero hb1m))
      ((map_ne_zero_iff _ (IsFractionRing.injective A _)).mpr (nonZeroDivisors.ne_zero hb2m))
  rw [s1, s2]
  have hc : algebraMap (FractionRing A)[X] (RatFunc (FractionRing A))
      (C (algebraMap A (FractionRing A) (b1 : A) * algebraMap A (FractionRing A) (b2 : A))) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (by simpa using hne)
  rw [map_mul _ (C _) (RatFunc.num z), map_mul _ (C _) (RatFunc.denom z),
    mul_div_mul_left _ _ hc, RatFunc.num_div_denom]

/-- `Frac (A[X]) ≃+* RatFunc (Frac A)`. -/
def fractionRingPolynomialEquiv : FractionRing A[X] ≃+* RatFunc (FractionRing A) :=
  letI := (polyToRatFunc A).toAlgebra
  haveI := polyToRatFunc_isFractionRing A
  (FractionRing.algEquiv A[X] (RatFunc (FractionRing A))).toRingEquiv

end FracPoly

/-- `ℚ(t₀, …, t_{n-1})` is Hilbertian, given that `ℚ` and all rational function fields over
fields of this form are. -/
theorem isHilbertian_fractionRing_mvPolynomial_of (hQ : IsHilbertian ℚ)
    (hR : ∀ K : Type, ∀ _ : Field K, CharZero K → IsHilbertian K → IsHilbertian (RatFunc K)) (n : ℕ) :
    IsHilbertian (FractionRing (MvPolynomial (Fin n) ℚ)) := by
  induction n with
  | zero =>
    refine isHilbertian_of_ringEquiv ?_ hQ
    have hF : IsField (MvPolynomial (Fin 0) ℚ) :=
      (MvPolynomial.isEmptyAlgEquiv ℚ (Fin 0)).toMulEquiv.isField (Field.toIsField ℚ)
    exact ((RingEquiv.ofBijective (algebraMap (MvPolynomial (Fin 0) ℚ)
      (FractionRing (MvPolynomial (Fin 0) ℚ)))
      ⟨IsFractionRing.injective _ _, IsFractionRing.surjective_iff_isField.mpr hF⟩).symm.trans
      (MvPolynomial.isEmptyAlgEquiv ℚ (Fin 0)).toRingEquiv).symm
  | succ n ih =>
    refine isHilbertian_of_ringEquiv ?_ (hR (FractionRing (MvPolynomial (Fin n) ℚ)) inferInstance inferInstance ih)
    exact (fractionRingPolynomialEquiv (MvPolynomial (Fin n) ℚ)).symm.trans
      (IsFractionRing.ringEquivOfRingEquiv (MvPolynomial.finSuccEquiv ℚ n).toRingEquiv.symm)

end KLOS

end
