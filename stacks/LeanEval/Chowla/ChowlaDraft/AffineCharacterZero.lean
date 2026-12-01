module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.AffineCharacterRestriction
public import LeanEval.Chowla.ChowlaDraft.CRTJacobiConductor

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Affine character restriction with arbitrary offset

Extends the affine restriction of quadratic characters to arbitrary (possibly zero) offsets via the gcd factorization of the modulus, and defines the canonical residual character `affineResidualCharacter` on the factor coprime to the affine multiplier.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT

open scoped Polynomial ChowlaAndTwinPrimeOverFqT

/-- Affine restriction with arbitrary offset, retaining the canonical CRT character
and allowing a zero scalar. -/
theorem affine_character_restriction_of_factors_allow_zero {F : Type*} [CommRing F]
    {G E a M : F[X]} (hGE : IsCoprime G E) (hGM : G ∣ M) (hEM : IsCoprime E M)
    (χ : MulChar (F[X] ⧸ Ideal.span {G*E}) ℤ) (hχ : χ.IsQuadratic) :
    ∃ w : F[X], ∃ S : ℤ, (S=0 ∨ S=1 ∨ S = -1) ∧
      (S=0 ↔ ¬ IsUnit (Ideal.Quotient.mk (Ideal.span {G}) a)) ∧ ∀ g : F[X],
        χ (Ideal.Quotient.mk (Ideal.span {G*E}) (a+M*g)) =
          S * (polynomialCharacterCRT hGE χ).2
            (Ideal.Quotient.mk (Ideal.span {E}) (w+g)) := by
  let πG := Ideal.Quotient.mk (Ideal.span {G})
  let πE := Ideal.Quotient.mk (Ideal.span {E})
  let χG := (polynomialCharacterCRT hGE χ).1
  let χE := (polynomialCharacterCRT hGE χ).2
  have hquad := (polynomialCharacterCRT_isQuadratic_iff hGE χ).mp hχ
  have hMunit : IsUnit (πE M) := isUnit_quotient_mk_of_isCoprime hEM
  have hMne : χE (πE M) ≠ 0 := MulChar.apply_ne_zero_iff.mpr hMunit
  have hMSign := quadratic_character_sign_of_isUnit hquad.2 hMunit
  obtain ⟨u, hu⟩ := hMunit
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective
    ((↑(u⁻¹) : F[X] ⧸ Ideal.span {E}) * πE a)
  have hMw : πE M * πE w = πE a := by
    change πE w = _ at hw
    rw [hw, ← hu]
    simp [← mul_assoc]
  have hGzero : πG M = 0 := (Ideal.Quotient.eq_zero_iff_dvd G M).mpr hGM
  refine ⟨w, χG (πG a) * χE (πE M), ?_, ?_, ?_⟩
  · rcases hquad.1 (πG a) with h | h | h <;>
      rcases hMSign with h' | h' <;> simp [χG, χE, h, h']
  · rw [mul_eq_zero, or_iff_left hMne, MulChar.apply_eq_zero_iff]
  · intro g
    rw [polynomialCharacterCRT_eval hGE χ]
    change χG (πG (a+M*g)) * χE (πE (a+M*g)) = _
    have hG : πG (a+M*g) = πG a := by simp [map_add, map_mul, hGzero]
    have hE : πE (a+M*g) = πE M * πE (w+g) := by
      rw [map_add, map_mul, map_add, mul_add, hMw]
    rw [hG, hE, map_mul, mul_assoc]

variable {F : Type*} [Field F] {R : F[X]}

/-- The gcd decomposition underlying affine restriction. -/
theorem affine_gcd_product (hR : R.Monic) (M : F[X]) :
    gcd R M * (R / gcd R M) = R :=
  EuclideanDomain.mul_div_cancel' (gcd_ne_zero_of_left hR.ne_zero) (gcd_dvd_left R M)

/-- The gcd and its complementary factor are coprime for a squarefree modulus. -/
theorem affine_gcd_isCoprime (hR : R.Monic) (hs : Squarefree R) (M : F[X]) :
    IsCoprime (gcd R M) (R / gcd R M) :=
  (IsRelPrime.of_squarefree_mul ((affine_gcd_product hR M).symm ▸ hs)).isCoprime

/-- Transport a character to the gcd factorization of its modulus. -/
noncomputable def affineProductCharacter (hR : R.Monic) (M : F[X])
    (χ : MulChar (F[X] ⧸ Ideal.span {R}) ℤ) :
    MulChar (F[X] ⧸ Ideal.span {gcd R M * (R / gcd R M)}) ℤ :=
  mulCharDomainEquiv
    (Ideal.quotEquivOfEq (congrArg (fun A : F[X] ↦ Ideal.span {A})
      (affine_gcd_product hR M).symm)).toMulEquiv χ

@[simp] theorem affineProductCharacter_mk (hR : R.Monic) (M : F[X])
    (χ : MulChar (F[X] ⧸ Ideal.span {R}) ℤ) (f : F[X]) :
    affineProductCharacter hR M χ
      (Ideal.Quotient.mk (Ideal.span {gcd R M * (R / gcd R M)}) f) =
        χ (Ideal.Quotient.mk (Ideal.span {R}) f) := by
  let e : (F[X] ⧸ Ideal.span {R}) ≃+*
      (F[X] ⧸ Ideal.span {gcd R M * (R / gcd R M)}) :=
    Ideal.quotEquivOfEq (congrArg (fun A : F[X] ↦ Ideal.span {A})
      (affine_gcd_product hR M).symm)
  have he : e (Ideal.Quotient.mk (Ideal.span {R}) f) =
      Ideal.Quotient.mk (Ideal.span {gcd R M * (R / gcd R M)}) f :=
    Ideal.quotEquivOfEq_mk _ _
  change mulCharDomainEquiv e.toMulEquiv χ _ = _
  rw [← he]
  exact mulCharDomainEquiv_apply_image e.toMulEquiv χ _

/-- The canonical residual character on the factor coprime to the affine multiplier. -/
noncomputable def affineResidualCharacter (hR : R.Monic) (hs : Squarefree R) (M : F[X])
    (χ : MulChar (F[X] ⧸ Ideal.span {R}) ℤ) :
    MulChar (F[X] ⧸ Ideal.span {R / gcd R M}) ℤ :=
  (polynomialCharacterCRT (affine_gcd_isCoprime hR hs M) (affineProductCharacter hR M χ)).2

/-- Arbitrary affine offsets restrict to the canonical residual character with
scalar zero precisely at nonunits modulo the removed factor. -/
theorem affine_character_restriction_allow_zero (hR : R.Monic) (hs : Squarefree R)
    (a M : F[X]) (χ : MulChar (F[X] ⧸ Ideal.span {R}) ℤ) (hχ : χ.IsQuadratic) :
    (affineResidualCharacter hR hs M χ).IsQuadratic ∧
      ∃ w : F[X], ∃ S : ℤ, (S=0 ∨ S=1 ∨ S = -1) ∧
        (S=0 ↔ ¬ IsUnit (Ideal.Quotient.mk (Ideal.span {gcd R M}) a)) ∧ ∀ g : F[X],
          χ (Ideal.Quotient.mk (Ideal.span {R}) (a+M*g)) =
            S * affineResidualCharacter hR hs M χ
              (Ideal.Quotient.mk (Ideal.span {R / gcd R M}) (w+g)) := by
  have hχ' : (affineProductCharacter hR M χ).IsQuadratic := by
    intro x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [affineProductCharacter_mk]
    exact hχ _
  have hquad := (polynomialCharacterCRT_isQuadratic_iff
    (affine_gcd_isCoprime hR hs M) (affineProductCharacter hR M χ)).mp hχ'
  refine ⟨hquad.2, ?_⟩
  obtain ⟨w, S, hS, hz, heval⟩ := affine_character_restriction_of_factors_allow_zero
    (affine_gcd_isCoprime hR hs M) (gcd_dvd_right R M)
    (isCoprime_div_gcd_of_squarefree hR.ne_zero hs) (affineProductCharacter hR M χ) hχ'
  refine ⟨w, S, hS, hz, ?_⟩
  intro g
  simpa only [affineProductCharacter_mk, affineResidualCharacter] using heval g

variable [Fintype F]

/-- A bad offset gives the identically zero affine function. -/
theorem affine_character_eq_zero_of_not_isCoprime (hR : R.Monic) (hs : Squarefree R)
    (a M : F[X]) (χ : MulChar (F[X] ⧸ Ideal.span {R}) ℤ) (hχ : χ.IsQuadratic)
    (ha : ¬ IsCoprime (gcd R M) a) (g : F[X]) :
    χ (Ideal.Quotient.mk (Ideal.span {R}) (a+M*g)) = 0 := by
  obtain ⟨_, w, S, _, hz, heval⟩ := affine_character_restriction_allow_zero hR hs a M χ hχ
  have hzero : S=0 := hz.mpr (by
    rwa [isUnit_mk_iff_isCoprime (monic_gcd_of_left_ne_zero hR.ne_zero)])
  rw [heval, hzero, zero_mul]

/-- For radical Jacobi, the canonical residual is principal exactly when the odd
prime support divides the multiplier, independently of the affine offset. -/
theorem affineResidualCharacter_radicalJacobi_eq_one_iff {D : F[X]}
    (hF : ringChar F ≠ 2) (hD : D.Monic) (M : F[X]) :
    affineResidualCharacter (monic_polynomialRadical D) (squarefree_polynomialRadical D)
      M (radicalJacobi hD) = 1 ↔ oddRadical D ∣ M := by
  let hR := monic_polynomialRadical D
  let hs := squarefree_polynomialRadical D
  change (polynomialCharacterCRT (affine_gcd_isCoprime hR hs M)
    (affineProductCharacter hR M (radicalJacobi hD))).2 = 1 ↔ _
  rw [polynomialCharacterCRT_jacobi_snd_eq_one_iff hF hD
    (monic_gcd_of_left_ne_zero hR.ne_zero) (monic_div_gcd hR)
    (affine_gcd_isCoprime hR hs M) (affine_gcd_product hR M) _ (by
      intro f
      rw [affineProductCharacter_mk, radicalJacobi_mk])]
  exact ⟨fun h ↦ h.trans (gcd_dvd_right _ _),
    fun h ↦ dvd_gcd (oddRadical_dvd_polynomialRadical D) h⟩

end ChowlaAndTwinPrimeOverFqT
