module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.MultiplicativeFourier

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-! Multiplicative Fourier transport from original polynomial unit support to a divisor modulus. -/

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial
open scoped BigOperators Classical
noncomputable section

variable {F : Type*} [Field F]

/-- Original-modulus coprimality gives a unit modulo every divisor. -/
theorem polynomial_isUnit_mk_of_coprime_divisor {M C f : F[X]} (hCM : C ∣ M)
    (hf : IsCoprime f M) : IsUnit (AdjoinRoot.mk C f) := by
  have h := (hf.symm.of_isCoprime_of_dvd_left hCM).map (AdjoinRoot.mk C)
  rwa [AdjoinRoot.mk_self, isCoprime_zero_left] at h

/-- The actual unit residue modulo the divisor modulus. -/
def polynomialUnitOfCoprimeDivisor {M C f : F[X]} (hCM : C ∣ M)
    (hf : IsCoprime f M) : (AdjoinRoot C)ˣ :=
  (polynomial_isUnit_mk_of_coprime_divisor hCM hf).unit

@[simp] theorem polynomialUnitOfCoprimeDivisor_coe {M C f : F[X]} (hCM : C ∣ M)
    (hf : IsCoprime f M) : (polynomialUnitOfCoprimeDivisor hCM hf : AdjoinRoot C) =
      AdjoinRoot.mk C f := (polynomial_isUnit_mk_of_coprime_divisor hCM hf).unit_spec

/-- The polynomial multiplicative twist is the actual zero-extended residue character. -/
def polynomialMulCharTwist (C : F[X]) (χ : MulChar (AdjoinRoot C) ℂ) : F[X] →* ℂ :=
  χ.toMonoidHom.comp (AdjoinRoot.mk C).toMonoidHom

@[simp] theorem polynomialMulCharTwist_apply (C : F[X]) (χ : MulChar (AdjoinRoot C) ℂ)
    (f : F[X]) : polynomialMulCharTwist C χ f = χ (AdjoinRoot.mk C f) := rfl

/-- Principal character values are one on the original unit support. -/
theorem polynomialMulCharTwist_principal {M C f : F[X]} (hCM : C ∣ M)
    (hf : IsCoprime f M) : polynomialMulCharTwist C 1 f = 1 :=
  MulChar.one_apply (polynomial_isUnit_mk_of_coprime_divisor hCM hf)

/-- Nonunits of the divisor quotient are still sent to zero by the twist. -/
theorem polynomialMulCharTwist_nonunit (C : F[X]) (χ : MulChar (AdjoinRoot C) ℂ)
    {f : F[X]} (hf : ¬ IsUnit (AdjoinRoot.mk C f)) : polynomialMulCharTwist C χ f = 0 :=
  χ.map_nonunit hf

variable {C : F[X]} [Fintype (AdjoinRoot C)]

/-- Every polynomial twist has norm at most one, without a monicity restriction. -/
theorem norm_polynomialMulCharTwist_le_one (χ : MulChar (AdjoinRoot C) ℂ) (f : F[X]) :
    ‖polynomialMulCharTwist C χ f‖ ≤ 1 :=
  norm_mulChar_comp_le_one (AdjoinRoot.mk C).toMonoidHom χ f

/-- Transport the full Fourier bound while retaining the original modulus support. -/
theorem norm_polynomial_phase_fourier_le {A : Type*} [Fintype A] {M : F[X]}
    (hCM : C ∣ M) (p : A → F[X]) (hp : ∀ a, IsCoprime (p a) M)
    (w : A → ℂ) {f : (AdjoinRoot C)ˣ → ℂ} (hf : ∀ u, ‖f u‖ ≤ 1)
    {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ χ : MulChar (AdjoinRoot C) ℂ, ‖∑ a, w a*polynomialMulCharTwist C χ (p a)‖ ≤ B) :
    ‖∑ a, w a*f (polynomialUnitOfCoprimeDivisor hCM (hp a))‖ ≤
      (Fintype.card (AdjoinRoot C) : ℝ)*B := by
  apply norm_weighted_multiplicative_fourier_le_card
    (fun a => polynomialUnitOfCoprimeDivisor hCM (hp a)) w hf hB
  intro χ
  simpa only [polynomialUnitOfCoprimeDivisor_coe, polynomialMulCharTwist_apply] using hb χ

/-- The transported estimate retains the principal sum separately. -/
theorem norm_polynomial_phase_fourier_le_principal {A : Type*} [Fintype A] {M : F[X]}
    (hCM : C ∣ M) (p : A → F[X]) (hp : ∀ a, IsCoprime (p a) M)
    (w : A → ℂ) {f : (AdjoinRoot C)ˣ → ℂ} (hf : ∀ u, ‖f u‖ ≤ 1)
    {B : ℝ} (hb : ∀ χ : MulChar (AdjoinRoot C) ℂ, χ ≠ 1 →
      ‖∑ a, w a*polynomialMulCharTwist C χ (p a)‖ ≤ B) :
    ‖∑ a, w a*f (polynomialUnitOfCoprimeDivisor hCM (hp a))‖ ≤
      ‖∑ a, w a‖ + ((Fintype.card (AdjoinRoot C)ˣ-1 : ℕ) : ℝ)*B := by
  apply norm_weighted_multiplicative_fourier_le_principal
    (fun a => polynomialUnitOfCoprimeDivisor hCM (hp a)) w hf
  intro χ hχ
  simpa only [polynomialUnitOfCoprimeDivisor_coe, polynomialMulCharTwist_apply] using hb χ hχ

end
end ChowlaAndTwinPrimeOverFqT
