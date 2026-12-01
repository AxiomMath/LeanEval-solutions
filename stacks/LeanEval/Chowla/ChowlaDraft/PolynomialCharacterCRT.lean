module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.CharacterProduct

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Chinese remainder theorem for polynomial characters

Transport of multiplicative characters along ring isomorphisms and the CRT isomorphism `F[X]/(MN) ≃ F[X]/M × F[X]/N` for coprime `M, N`, yielding a factorization of characters of `F[X]/(MN)` into characters modulo `M` and `N`.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT

open scoped Polynomial

section Transport

variable {R S T : Type*} [CommMonoid R] [CommMonoid S] [CommMonoidWithZero T]

/-- Pullback of a character along an equivalence, which reflects units and nonunits. -/
def mulCharPullback (e : R ≃* S) (χ : MulChar S T) : MulChar R T where
  toMonoidHom := χ.toMonoidHom.comp e.toMonoidHom
  map_nonunit' _x hx := χ.map_nonunit (fun h ↦ hx ((MulEquiv.isUnit_map e).mp h))

@[simp] theorem mulCharPullback_apply (e : R ≃* S) (χ : MulChar S T) (x : R) :
    mulCharPullback e χ x = χ (e x) := rfl

/-- Multiplicatively equivalent domains have equivalent character groups. -/
def mulCharDomainEquiv (e : R ≃* S) : MulChar R T ≃* MulChar S T where
  toFun := mulCharPullback e.symm
  invFun := mulCharPullback e
  left_inv χ := by
    apply MulChar.ext'
    intro x
    simp
  right_inv χ := by
    apply MulChar.ext'
    intro x
    simp
  map_mul' χ ψ := by
    apply MulChar.ext'
    intro x
    simp [MulChar.mul_apply]

@[simp] theorem mulCharDomainEquiv_apply (e : R ≃* S) (χ : MulChar R T) (x : S) :
    mulCharDomainEquiv e χ x = χ (e.symm x) := rfl

@[simp] theorem mulCharDomainEquiv_apply_image (e : R ≃* S) (χ : MulChar R T) (x : R) :
    mulCharDomainEquiv e χ (e x) = χ x := by simp

end Transport

section PolynomialCRT

variable {F : Type*} [CommRing F] {M N : F[X]}

/-- Polynomial CRT for coprime moduli, including unit moduli and trivial quotient rings. -/
noncomputable def polynomialQuotientCRT (h : IsCoprime M N) :
    (F[X] ⧸ Ideal.span {M * N}) ≃+*
      (F[X] ⧸ Ideal.span {M}) × (F[X] ⧸ Ideal.span {N}) :=
  (Ideal.quotEquivOfEq (Ideal.span_singleton_mul_span_singleton M N).symm).trans
    (Ideal.quotientMulEquivQuotientProd (Ideal.span {M}) (Ideal.span {N})
      ((Ideal.isCoprime_span_singleton_iff M N).mpr h))

@[simp] theorem polynomialQuotientCRT_mk (h : IsCoprime M N) (f : F[X]) :
    polynomialQuotientCRT h (Ideal.Quotient.mk (Ideal.span {M * N}) f) =
      (Ideal.Quotient.mk (Ideal.span {M}) f, Ideal.Quotient.mk (Ideal.span {N}) f) := by
  apply Prod.ext
  · simp [polynomialQuotientCRT, Ideal.quotientMulEquivQuotientProd_fst]
  · simp [polynomialQuotientCRT, Ideal.quotientMulEquivQuotientProd_snd]

variable {T : Type*} [CommMonoidWithZero T]

/-- CRT decomposes characters into independent characters at coprime polynomial moduli. -/
noncomputable def polynomialCharacterCRT (h : IsCoprime M N) :
    MulChar (F[X] ⧸ Ideal.span {M * N}) T ≃*
      (MulChar (F[X] ⧸ Ideal.span {M}) T × MulChar (F[X] ⧸ Ideal.span {N}) T) :=
  (mulCharDomainEquiv (polynomialQuotientCRT h).toMulEquiv).trans mulCharProdEquiv

/-- CRT character evaluation is the product of the two residue-character values. -/
theorem polynomialCharacterCRT_eval (h : IsCoprime M N)
    (χ : MulChar (F[X] ⧸ Ideal.span {M * N}) T) (f : F[X]) :
    χ (Ideal.Quotient.mk (Ideal.span {M * N}) f) =
      (polynomialCharacterCRT h χ).1 (Ideal.Quotient.mk (Ideal.span {M}) f) *
      (polynomialCharacterCRT h χ).2 (Ideal.Quotient.mk (Ideal.span {N}) f) := by
  let η := mulCharDomainEquiv (polynomialQuotientCRT h).toMulEquiv χ
  change χ _ = mulCharFst η _ * mulCharSnd η _
  calc
    χ (Ideal.Quotient.mk (Ideal.span {M * N}) f) =
        η (polynomialQuotientCRT h (Ideal.Quotient.mk (Ideal.span {M * N}) f)) := by
      exact (mulCharDomainEquiv_apply_image (polynomialQuotientCRT h).toMulEquiv χ _).symm
    _ = _ := by
      rw [polynomialQuotientCRT_mk]
      exact mulChar_apply_prod η _ _

/-- A CRT character is principal exactly when both residue components are principal. -/
theorem polynomialCharacterCRT_eq_one_iff (h : IsCoprime M N)
    (χ : MulChar (F[X] ⧸ Ideal.span {M * N}) T) :
    χ = 1 ↔ (polynomialCharacterCRT h χ).1 = 1 ∧ (polynomialCharacterCRT h χ).2 = 1 := by
  rw [← (polynomialCharacterCRT h).map_eq_one_iff]
  exact Prod.ext_iff

/-- Nonprincipality of a CRT character occurs on at least one coprime component. -/
theorem polynomialCharacterCRT_ne_one_iff (h : IsCoprime M N)
    (χ : MulChar (F[X] ⧸ Ideal.span {M * N}) T) :
    χ ≠ 1 ↔ (polynomialCharacterCRT h χ).1 ≠ 1 ∨ (polynomialCharacterCRT h χ).2 ≠ 1 := by
  rw [ne_eq, polynomialCharacterCRT_eq_one_iff, not_and_or]

end PolynomialCRT

/-- Quadratic CRT characters are precisely pairs of quadratic residue characters. -/
theorem polynomialCharacterCRT_isQuadratic_iff {F T : Type*} [CommRing F] [CommRing T]
    [NoZeroDivisors T] [Nontrivial T] {M N : F[X]} (h : IsCoprime M N)
    (χ : MulChar (F[X] ⧸ Ideal.span {M * N}) T) :
    χ.IsQuadratic ↔ (polynomialCharacterCRT h χ).1.IsQuadratic ∧
      (polynomialCharacterCRT h χ).2.IsQuadratic := by
  rw [MulChar.isQuadratic_iff_sq_eq_one, MulChar.isQuadratic_iff_sq_eq_one,
    MulChar.isQuadratic_iff_sq_eq_one, ← (polynomialCharacterCRT h).map_eq_one_iff,
    map_pow, Prod.ext_iff]
  rfl

end ChowlaAndTwinPrimeOverFqT
