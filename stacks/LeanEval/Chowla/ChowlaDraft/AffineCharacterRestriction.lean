module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.PolynomialCharacterCRT
public import LeanEval.Chowla.ChowlaDraft.SquareRootClasses

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Affine restriction of quadratic characters

Restricting a quadratic character on a factored (monic squarefree) modulus to an affine progression `a + M*g` yields a translated character modulo the part of the modulus coprime to `M`. Main results: `affine_character_restriction_of_factors` and its existence forms `exists_affine_character_restriction*`.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT

open scoped Polynomial ChowlaAndTwinPrimeOverFqT

/-- Coprimality makes a residue class invertible, even when the quotient is trivial. -/
theorem isUnit_quotient_mk_of_isCoprime {A : Type*} [CommRing A] {D f : A}
    (h : IsCoprime D f) : IsUnit (Ideal.Quotient.mk (Ideal.span {D}) f) := by
  have hh := h.map (Ideal.Quotient.mk (Ideal.span {D}))
  have hD : Ideal.Quotient.mk (Ideal.span {D}) D = 0 :=
    (Ideal.Quotient.eq_zero_iff_dvd D D).mpr dvd_rfl
  rwa [hD, isCoprime_zero_left] at hh

/-- A quadratic integer-valued character is a sign at each unit. -/
theorem quadratic_character_sign_of_isUnit {A : Type*} [CommMonoid A]
    {χ : MulChar A ℤ} (hχ : χ.IsQuadratic) {x : A} (hx : IsUnit x) :
    χ x = 1 ∨ χ x = -1 := by
  rcases hχ x with hzero | hsign
  · exact False.elim ((MulChar.apply_ne_zero_iff.mpr hx) hzero)
  · exact hsign

/-- A quadratic character on a factored modulus restricts to a translated character
on the coprime factor, with a constant sign. -/
theorem affine_character_restriction_of_factors {F : Type*} [CommRing F]
    {G E a M : F[X]} (hGE : IsCoprime G E) (hGM : G ∣ M)
    (hEM : IsCoprime E M) (hGa : IsCoprime G a)
    (χ : MulChar (F[X] ⧸ Ideal.span {G * E}) ℤ) (hχ : χ.IsQuadratic) :
    ∃ w : F[X], ∃ S : ℤ, (S = 1 ∨ S = -1) ∧ ∀ g : F[X],
      χ (Ideal.Quotient.mk (Ideal.span {G * E}) (a + M * g)) =
        S * (polynomialCharacterCRT hGE χ).2
          (Ideal.Quotient.mk (Ideal.span {E}) (w + g)) := by
  let πG := Ideal.Quotient.mk (Ideal.span {G})
  let πE := Ideal.Quotient.mk (Ideal.span {E})
  let χG := (polynomialCharacterCRT hGE χ).1
  let χE := (polynomialCharacterCRT hGE χ).2
  have hquad := (polynomialCharacterCRT_isQuadratic_iff hGE χ).mp hχ
  have haunit : IsUnit (πG a) := isUnit_quotient_mk_of_isCoprime hGa
  have hMunit : IsUnit (πE M) := isUnit_quotient_mk_of_isCoprime hEM
  obtain ⟨u, hu⟩ := hMunit
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective
    ((↑(u⁻¹) : F[X] ⧸ Ideal.span {E}) * πE a)
  have hMw : πE M * πE w = πE a := by
    change πE w = _ at hw
    rw [hw, ← hu]
    simp [← mul_assoc]
  have hGzero : πG M = 0 := (Ideal.Quotient.eq_zero_iff_dvd G M).mpr hGM
  have haSign : χG (πG a) = 1 ∨ χG (πG a) = -1 :=
    quadratic_character_sign_of_isUnit hquad.1 haunit
  have hMSign : χE (πE M) = 1 ∨ χE (πE M) = -1 :=
    quadratic_character_sign_of_isUnit hquad.2 (⟨u, hu⟩ : IsUnit (πE M))
  refine ⟨w, χG (πG a) * χE (πE M), ?_, ?_⟩
  · rcases haSign with h | h <;> rcases hMSign with h' | h' <;> simp [h, h']
  · intro g
    rw [polynomialCharacterCRT_eval]
    change χG (πG (a + M * g)) * χE (πE (a + M * g)) = _
    have hG : πG (a + M * g) = πG a := by simp [map_add, map_mul, hGzero]
    have hE : πE (a + M * g) = πE M * πE (w + g) := by
      rw [map_add, map_mul, map_add, mul_add, hMw]
    rw [hG, hE, map_mul, mul_assoc]

/-- Existential form of the canonical affine restriction. -/
theorem exists_affine_character_restriction_of_factors {F : Type*} [CommRing F]
    {G E a M : F[X]} (hGE : IsCoprime G E) (hGM : G ∣ M)
    (hEM : IsCoprime E M) (hGa : IsCoprime G a)
    (χ : MulChar (F[X] ⧸ Ideal.span {G * E}) ℤ) (hχ : χ.IsQuadratic) :
    ∃ χE : MulChar (F[X] ⧸ Ideal.span {E}) ℤ, χE.IsQuadratic ∧
      ∃ w : F[X], ∃ S : ℤ, (S = 1 ∨ S = -1) ∧ ∀ g : F[X],
        χ (Ideal.Quotient.mk (Ideal.span {G * E}) (a + M * g)) =
          S * χE (Ideal.Quotient.mk (Ideal.span {E}) (w + g)) := by
  obtain ⟨w, S, hS, heval⟩ :=
    affine_character_restriction_of_factors hGE hGM hEM hGa χ hχ
  exact ⟨(polynomialCharacterCRT hGE χ).2,
    ((polynomialCharacterCRT_isQuadratic_iff hGE χ).mp hχ).2, w, S, hS, heval⟩

/-- Affine restriction of a quadratic character on a monic squarefree modulus.
The remaining modulus is `R / gcd R M`; unit factors require no exceptions. -/
theorem exists_affine_character_restriction {F : Type*} [Field F]
    {R a M : F[X]} (hR : R.Monic) (hs : Squarefree R) (haM : IsCoprime a M)
    (χ : MulChar (F[X] ⧸ Ideal.span {R}) ℤ) (hχ : χ.IsQuadratic) :
    ∃ χE : MulChar (F[X] ⧸ Ideal.span {R / gcd R M}) ℤ, χE.IsQuadratic ∧
      ∃ w : F[X], ∃ S : ℤ, (S = 1 ∨ S = -1) ∧ ∀ g : F[X],
        χ (Ideal.Quotient.mk (Ideal.span {R}) (a + M * g)) =
          S * χE (Ideal.Quotient.mk (Ideal.span {R / gcd R M}) (w + g)) := by
  classical
  obtain ⟨G, hGd⟩ : ∃ G : F[X], G = gcd R M := ⟨_, rfl⟩
  obtain ⟨E, hEd⟩ : ∃ E : F[X], E = R / G := ⟨_, rfl⟩
  rw [← hGd, ← hEd]
  have hG : G ≠ 0 := hGd ▸ gcd_ne_zero_of_left hR.ne_zero
  have hprod : G * E = R := by
    rw [hEd]; exact EuclideanDomain.mul_div_cancel' hG (hGd ▸ gcd_dvd_left R M)
  have hGE : IsCoprime G E :=
    (IsRelPrime.of_squarefree_mul (hprod.symm ▸ hs)).isCoprime
  have hGM : G ∣ M := hGd ▸ gcd_dvd_right R M
  have hEM : IsCoprime E M := by
    apply IsRelPrime.isCoprime
    intro d hdE hdM
    have hdR : d ∣ R := hdE.trans (by rw [← hprod]; exact dvd_mul_left E G)
    exact hGE.isUnit_of_dvd' (hGd ▸ dvd_gcd hdR hdM) hdE
  have hGa : IsCoprime G a := by
    obtain ⟨k, hk⟩ := hGM
    have h := haM.symm
    rw [hk] at h
    exact h.of_mul_left_left
  let e : (F[X] ⧸ Ideal.span {R}) ≃+* (F[X] ⧸ Ideal.span {G * E}) :=
    Ideal.quotEquivOfEq (congrArg (fun A : F[X] ↦ Ideal.span {A}) hprod.symm)
  let χ' := mulCharDomainEquiv e.toMulEquiv χ
  have hχ' : χ'.IsQuadratic := fun x ↦ hχ (e.symm x)
  obtain ⟨χE, hχE, w, S, hS, heval⟩ :=
    exists_affine_character_restriction_of_factors hGE hGM hEM hGa χ' hχ'
  refine ⟨χE, hχE, w, S, hS, ?_⟩
  intro g
  have he : e (Ideal.Quotient.mk (Ideal.span {R}) (a + M * g)) =
      Ideal.Quotient.mk (Ideal.span {G * E}) (a + M * g) :=
    Ideal.quotEquivOfEq_mk _ _
  have hval := mulCharDomainEquiv_apply_image e.toMulEquiv χ
    (Ideal.Quotient.mk (Ideal.span {R}) (a + M * g))
  change χ' (e (Ideal.Quotient.mk (Ideal.span {R}) (a + M * g))) = _ at hval
  rw [he] at hval
  exact hval.symm.trans (heval g)

end ChowlaAndTwinPrimeOverFqT
