module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.JacobiConductor

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Chinese remainder transport of the radical Jacobi character

On a factorization of the modulus, the second CRT component of a character is principal exactly under a conductor condition; transports the radical Jacobi character to a product (`radicalJacobiOnProduct`) and characterizes when its remaining component is principal.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT

open scoped Polynomial

section General

variable {F T : Type*} [CommRing F] [CommMonoidWithZero T] {G E : F[X]}

/-- The second CRT character is principal precisely when the original character is
trivial on units congruent to one modulo the first factor. -/
theorem polynomialCharacterCRT_snd_eq_one_iff (hGE : IsCoprime G E)
    (χ : MulChar (F[X] ⧸ Ideal.span {G*E}) T) :
    (polynomialCharacterCRT hGE χ).2 = 1 ↔
      ∀ f : F[X], IsUnit (Ideal.Quotient.mk (Ideal.span {G*E}) f) →
        G ∣ f-1 → χ (Ideal.Quotient.mk (Ideal.span {G*E}) f) = 1 := by
  let e := polynomialQuotientCRT hGE
  constructor
  · intro hχ f hf hG
    have hG1 : Ideal.Quotient.mk (Ideal.span {G}) f = 1 := by
      have hz := (Ideal.Quotient.eq_zero_iff_dvd G (f-1)).mpr hG
      simpa only [map_sub, map_one, sub_eq_zero] using hz
    have hu := (MulEquiv.isUnit_map e).mpr hf
    rw [polynomialQuotientCRT_mk] at hu
    have hEu := (Prod.isUnit_iff.mp hu).2
    rw [polynomialCharacterCRT_eval hGE χ, hG1, map_one, one_mul, hχ, MulChar.one_apply hEu]
  · intro h
    apply MulChar.ext
    intro u
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective
      (e.symm (1, (u : F[X] ⧸ Ideal.span {E})))
    have he : e (Ideal.Quotient.mk (Ideal.span {G*E}) f) = (1, (u : F[X] ⧸ Ideal.span {E})) := by
      rw [hf, e.apply_symm_apply]
    have hG1 : Ideal.Quotient.mk (Ideal.span {G}) f = 1 := by
      simpa only [e, polynomialQuotientCRT_mk] using congrArg Prod.fst he
    have hunit : IsUnit (Ideal.Quotient.mk (Ideal.span {G*E}) f) := by
      apply (MulEquiv.isUnit_map e).mp
      rw [he]
      exact Prod.isUnit_iff.mpr ⟨isUnit_one, u.isUnit⟩
    have hG : G ∣ f-1 := (Ideal.Quotient.eq_zero_iff_dvd G (f-1)).mp (by
      rw [map_sub, map_one, hG1, sub_self])
    rw [MulChar.one_apply u.isUnit]
    change χ (e.symm (1, (u : F[X] ⧸ Ideal.span {E}))) = 1
    rw [← hf]
    exact h f hunit hG

end General

variable {F : Type*} [Field F] [Fintype F] {D G E : F[X]}

/-- The conductor criterion applies to any exact realization of radical Jacobi on a
coprime product modulus. -/
theorem polynomialCharacterCRT_jacobi_snd_eq_one_iff (hF : ringChar F ≠ 2)
    (hD : D.Monic) (hG : G.Monic) (hE : E.Monic) (hGE : IsCoprime G E)
    (hprod : G*E = polynomialRadical D)
    (χ : MulChar (F[X] ⧸ Ideal.span {G*E}) ℤ)
    (hχ : ∀ f : F[X], χ (Ideal.Quotient.mk (Ideal.span {G*E}) f) = jacobiSymbol D f) :
    (polynomialCharacterCRT hGE χ).2 = 1 ↔ oddRadical D ∣ G := by
  have hunit (f : F[X]) : IsUnit (Ideal.Quotient.mk (Ideal.span {G*E}) f) ↔
      IsCoprime D f := by
    rw [isUnit_mk_iff_isCoprime (hG.mul hE), hprod, isCoprime_polynomialRadical_iff hD]
  rw [polynomialCharacterCRT_snd_eq_one_iff]
  simp_rw [hunit, hχ]
  exact (oddRadical_dvd_iff_jacobiSymbol_eq_one hF hD).symm

/-- Transport the radical character to a specified factorization of its modulus. -/
noncomputable def radicalJacobiOnProduct (hD : D.Monic)
    (hprod : G*E = polynomialRadical D) : MulChar (F[X] ⧸ Ideal.span {G*E}) ℤ :=
  mulCharDomainEquiv
    (Ideal.quotEquivOfEq
      (congrArg (fun A : F[X] ↦ Ideal.span {A}) hprod.symm)).toMulEquiv (radicalJacobi hD)

@[simp] theorem radicalJacobiOnProduct_mk (hD : D.Monic)
    (hprod : G*E = polynomialRadical D) (f : F[X]) :
    radicalJacobiOnProduct hD hprod (Ideal.Quotient.mk (Ideal.span {G*E}) f) =
      jacobiSymbol D f := by
  let e : (F[X] ⧸ Ideal.span {polynomialRadical D}) ≃+*
      (F[X] ⧸ Ideal.span {G*E}) := Ideal.quotEquivOfEq
        (congrArg (fun A : F[X] ↦ Ideal.span {A}) hprod.symm)
  have he : e (Ideal.Quotient.mk (Ideal.span {polynomialRadical D}) f) =
      Ideal.Quotient.mk (Ideal.span {G*E}) f := Ideal.quotEquivOfEq_mk _ _
  change mulCharDomainEquiv e.toMulEquiv (radicalJacobi hD) _ = _
  rw [← he]
  exact mulCharDomainEquiv_apply_image e.toMulEquiv (radicalJacobi hD)
    (Ideal.Quotient.mk (Ideal.span {polynomialRadical D}) f)

/-- The transported radical character is quadratic. -/
theorem radicalJacobiOnProduct_isQuadratic (hD : D.Monic)
    (hprod : G*E = polynomialRadical D) : (radicalJacobiOnProduct hD hprod).IsQuadratic := by
  intro x
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [radicalJacobiOnProduct_mk]
  exact jacobiSymbol_trichotomy D f

/-- The remaining CRT component is principal exactly when all odd prime factors have
been removed into the first factor. Unit factors are allowed. -/
theorem radicalJacobiOnProduct_snd_eq_one_iff (hF : ringChar F ≠ 2)
    (hD : D.Monic) (hG : G.Monic) (hE : E.Monic) (hGE : IsCoprime G E)
    (hprod : G*E = polynomialRadical D) :
    (polynomialCharacterCRT hGE (radicalJacobiOnProduct hD hprod)).2 = 1 ↔
      oddRadical D ∣ G :=
  polynomialCharacterCRT_jacobi_snd_eq_one_iff hF hD hG hE hGE hprod _
    (radicalJacobiOnProduct_mk hD hprod)

end ChowlaAndTwinPrimeOverFqT
