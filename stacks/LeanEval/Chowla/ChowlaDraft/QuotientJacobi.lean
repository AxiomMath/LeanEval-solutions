module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.PolynomialCharacterCRT
public import LeanEval.Chowla.ChowlaDraft.PolynomialJacobi

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# The Jacobi symbol as a character of the quotient ring

For monic `D`, the Jacobi symbol `f ↦ (f / D)` descends to a multiplicative character `quotientJacobi` of `F[X] ⧸ (D)` with values in `ℤ` (and its cast to any ring); it is quadratic and vanishes exactly on non-units.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT

open scoped Polynomial

variable {F : Type*} [Field F] [Fintype F] {D M N : F[X]}

/-- The polynomial Jacobi symbol descends to residue classes modulo its monic denominator. -/
noncomputable def quotientJacobiValue (hD : D.Monic) : (F[X] ⧸ Ideal.span {D}) → ℤ :=
  Quotient.lift (jacobiSymbol D) (by
    intro f g h
    apply jacobiSymbol_eq_of_dvd_sub hD
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (Quotient.sound h)))

/-- The value of `quotientJacobiValue` on a class is the Jacobi symbol of any representative. -/
@[simp] theorem quotientJacobiValue_mk (hD : D.Monic) (f : F[X]) :
    quotientJacobiValue hD (Ideal.Quotient.mk (Ideal.span {D}) f) = jacobiSymbol D f := rfl

/-- The residue Jacobi symbol as a multiplicative character, including unit denominators. -/
noncomputable def quotientJacobi (hD : D.Monic) : MulChar (F[X] ⧸ Ideal.span {D}) ℤ where
  toMonoidHom :=
    { toFun := quotientJacobiValue hD
      map_one' := jacobiSymbol_one_right D
      map_mul' := by
        intro x y
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
        exact jacobiSymbol_mul hD f g }
  map_nonunit' := by
    intro x hx
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    apply (jacobiSymbol_eq_zero_iff hD f).mpr
    intro hcop
    apply hx
    have h := hcop.map (Ideal.Quotient.mk (Ideal.span {D}))
    have hD0 : Ideal.Quotient.mk (Ideal.span {D}) D = 0 :=
      (Ideal.Quotient.eq_zero_iff_dvd D D).mpr dvd_rfl
    rwa [hD0, isCoprime_zero_left] at h

/-- The character `quotientJacobi` evaluates on a class to the Jacobi symbol of any representative. -/
@[simp] theorem quotientJacobi_mk (hD : D.Monic) (f : F[X]) :
    quotientJacobi hD (Ideal.Quotient.mk (Ideal.span {D}) f) = jacobiSymbol D f := rfl

/-- The quotient character is quadratic. -/
theorem quotientJacobi_isQuadratic (hD : D.Monic) : (quotientJacobi hD).IsQuadratic := by
  intro x
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact jacobiSymbol_trichotomy D f

/-- Zero values occur exactly on nonunits of the residue ring. -/
theorem quotientJacobi_eq_zero_iff (hD : D.Monic) (x : F[X] ⧸ Ideal.span {D}) :
    quotientJacobi hD x = 0 ↔ ¬ IsUnit x := MulChar.apply_eq_zero_iff

/-- The quotient-unit criterion is equivalent to coprimality with the denominator. -/
theorem isUnit_mk_iff_isCoprime (hD : D.Monic) (f : F[X]) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {D}) f) ↔ IsCoprime D f := by
  have h := quotientJacobi_eq_zero_iff hD (Ideal.Quotient.mk (Ideal.span {D}) f)
  rw [quotientJacobi_mk, jacobiSymbol_eq_zero_iff hD] at h
  exact not_iff_not.mp h.symm

/-- At denominator one the Jacobi character is the principal character of the trivial ring. -/
@[simp] theorem quotientJacobi_one : quotientJacobi (F := F) Polynomial.monic_one = 1 := by
  apply MulChar.ext
  intro u
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (u : F[X] ⧸ Ideal.span {(1 : F[X])})
  rw [← hf, quotientJacobi_mk, jacobiSymbol_one_left]
  exact (MulChar.one_apply (hf.symm ▸ u.isUnit)).symm

/-- Coprime monic denominators split the quotient Jacobi character into their two symbols. -/
theorem quotientJacobi_crt (hM : M.Monic) (hN : N.Monic) (h : IsCoprime M N) :
    polynomialCharacterCRT h (quotientJacobi (hM.mul hN)) =
      (quotientJacobi hM, quotientJacobi hN) := by
  let e := polynomialCharacterCRT (T := ℤ) h
  apply e.symm.injective
  rw [e.symm_apply_apply]
  apply MulChar.ext'
  intro x
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  have he := polynomialCharacterCRT_eval h (e.symm (quotientJacobi hM, quotientJacobi hN)) f
  change _ = (e (e.symm (quotientJacobi hM, quotientJacobi hN))).1 _ *
    (e (e.symm (quotientJacobi hM, quotientJacobi hN))).2 _ at he
  rw [e.apply_symm_apply] at he
  simpa only [quotientJacobi_mk, jacobiSymbol_mul_left hM hN] using he.symm

section Cast

variable {T : Type*} [CommRing T]

/-- Integer-to-ring transport of the quotient Jacobi character; specialize to `T = ℂ`. -/
noncomputable def quotientJacobiCast (hD : D.Monic) : MulChar (F[X] ⧸ Ideal.span {D}) T :=
  (quotientJacobi hD).ringHomComp (Int.castRingHom T)

/-- The cast character `quotientJacobiCast` evaluates on a class to the cast Jacobi symbol of any representative. -/
@[simp] theorem quotientJacobiCast_mk (hD : D.Monic) (f : F[X]) :
    quotientJacobiCast (T := T) hD (Ideal.Quotient.mk (Ideal.span {D}) f) =
      (jacobiSymbol D f : T) := rfl

/-- The transported character remains quadratic. -/
theorem quotientJacobiCast_isQuadratic (hD : D.Monic) :
    (quotientJacobiCast (T := T) hD).IsQuadratic :=
  (quotientJacobi_isQuadratic hD).comp (Int.castRingHom T)

/-- In characteristic zero the transport preserves principality and nonprincipality. -/
theorem quotientJacobiCast_eq_one_iff [CharZero T] (hD : D.Monic) :
    quotientJacobiCast (T := T) hD = 1 ↔ quotientJacobi hD = 1 :=
  MulChar.ringHomComp_eq_one_iff (RingHom.injective_int (Int.castRingHom T))

/-- Ring-valued Jacobi characters have the same exact CRT factor pair. -/
theorem quotientJacobiCast_crt (hM : M.Monic) (hN : N.Monic) (h : IsCoprime M N) :
    polynomialCharacterCRT h (quotientJacobiCast (T := T) (hM.mul hN)) =
      (quotientJacobiCast hM, quotientJacobiCast hN) := by
  apply Prod.ext
  · apply MulChar.ext'
    intro x
    exact congrArg (Int.castRingHom T)
      (congrArg (fun z ↦ z.1 x) (quotientJacobi_crt hM hN h))
  · apply MulChar.ext'
    intro x
    exact congrArg (Int.castRingHom T)
      (congrArg (fun z ↦ z.2 x) (quotientJacobi_crt hM hN h))

end Cast

end ChowlaAndTwinPrimeOverFqT
