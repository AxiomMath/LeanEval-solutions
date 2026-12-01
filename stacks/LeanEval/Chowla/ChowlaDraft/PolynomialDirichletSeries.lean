import Mathlib
import LeanEval.Chowla.ChowlaDraft.VaughanDegreeDecomposition

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Dirichlet series of polynomial characters as power series

Packages the Dirichlet series and the Möbius Dirichlet series of a character of `F[X]/C` as power series in `T = q^{-s}`, with coefficient formulas and the Möbius–divisor identity over monic polynomials.
-/

section

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial UniqueFactorizationMonoid
open scoped Polynomial BigOperators Classical
noncomputable section
variable {F : Type*} [Field F]

/-- The formal Dirichlet series in the degree variable, for any quotient multiplicative character. -/
def polynomialDirichletSeries (C : F[X]) (χ : MulChar (AdjoinRoot C) ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (fun j => ∑' f : MonicDegree F j, χ (AdjoinRoot.mk C f.val))

/-- The formal Möbius-twisted Dirichlet series in the degree variable. -/
def polynomialMobiusDirichletSeries (C : F[X]) (χ : MulChar (AdjoinRoot C) ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (fun j => ∑' f : MonicDegree F j, (moebius f.val : ℂ)*χ (AdjoinRoot.mk C f.val))

@[simp] theorem coeff_polynomialDirichletSeries (C : F[X]) (χ : MulChar (AdjoinRoot C) ℂ) (j : ℕ) :
    PowerSeries.coeff j (polynomialDirichletSeries C χ)=
      ∑' f : MonicDegree F j, χ (AdjoinRoot.mk C f.val) := PowerSeries.coeff_mk _ _

@[simp] theorem coeff_polynomialMobiusDirichletSeries (C : F[X]) (χ : MulChar (AdjoinRoot C) ℂ) (j : ℕ) :
    PowerSeries.coeff j (polynomialMobiusDirichletSeries C χ)=
      ∑' f : MonicDegree F j, (moebius f.val : ℂ)*χ (AdjoinRoot.mk C f.val) := PowerSeries.coeff_mk _ _

/-- The monic degree-zero shell consists only of the unit polynomial. -/
theorem tsum_monicDegree_zero_complex (w : F[X] → ℂ) :
    (∑' f : MonicDegree F 0, w f.val)=w 1 := by
  let u : MonicDegree F 0 := ⟨1,monic_one,natDegree_one⟩
  have hu (f : MonicDegree F 0) : f=u :=
    Subtype.ext (f.property.1.natDegree_eq_zero.mp f.property.2)
  rw [tsum_eq_single u (fun f hf => (hf (hu f)).elim)]

@[simp] theorem constantCoeff_polynomialDirichletSeries (C : F[X]) (χ : MulChar (AdjoinRoot C) ℂ) :
    PowerSeries.constantCoeff (polynomialDirichletSeries C χ)=1 := by
  rw [polynomialDirichletSeries,PowerSeries.constantCoeff_mk,tsum_monicDegree_zero_complex (fun f => χ (AdjoinRoot.mk C f)),map_one,MulChar.map_one]

@[simp] theorem constantCoeff_polynomialMobiusDirichletSeries (C : F[X]) (χ : MulChar (AdjoinRoot C) ℂ) :
    PowerSeries.constantCoeff (polynomialMobiusDirichletSeries C χ)=1 := by
  rw [polynomialMobiusDirichletSeries,PowerSeries.constantCoeff_mk,
    tsum_monicDegree_zero_complex (fun f => (moebius f : ℂ)*χ (AdjoinRoot.mk C f)),
    moebius_one,map_one,MulChar.map_one]
  simp

/-- Polynomial Möbius divisor cancellation, after casting its finite sum to complex coefficients. -/
theorem tsum_moebius_monicDivisors_complex {f : F[X]} (hf : f.Monic) :
    (∑' a : monicDivisors f, (moebius a.val : ℂ))=if f=1 then 1 else 0 := by
  let := finite_monicDivisors_of_ne_zero hf.ne_zero
  let := Fintype.ofFinite (monicDivisors f)
  have hh := tsum_moebius_monicDivisors hf
  simp only [tsum_fintype] at hh ⊢
  exact_mod_cast hh

variable [Finite F]

/-- The character-weighted monic divisor convolution is the unit coefficient sequence. -/
theorem polynomialMobiusDirichletSeries_convolution (C : F[X]) (χ : MulChar (AdjoinRoot C) ℂ) (d : ℕ) :
    (∑ k ∈ Finset.range (d+1), PowerSeries.coeff k (polynomialMobiusDirichletSeries C χ)*
      PowerSeries.coeff (d-k) (polynomialDirichletSeries C χ))=if d=0 then 1 else 0 := by
  let : ∀ j : ℕ, Fintype (MonicDegree F j) := fun _ => Fintype.ofFinite _
  simp only [coeff_polynomialMobiusDirichletSeries,coeff_polynomialDirichletSeries]
  have hpair :
      (∑ k ∈ Finset.range (d+1), (∑' f : MonicDegree F k, (moebius f.val : ℂ)*χ (AdjoinRoot.mk C f.val))*
        ∑' g : MonicDegree F (d-k), χ (AdjoinRoot.mk C g.val))=
      ∑ k ∈ Finset.range (d+1), ∑' f : MonicDegree F k, ∑' g : MonicDegree F (d-k),
        (moebius f.val : ℂ)*χ (AdjoinRoot.mk C (f.val*g.val)) := by
    apply Finset.sum_congr rfl
    intro k _
    simp only [tsum_fintype,Finset.sum_mul,Finset.mul_sum,map_mul,mul_assoc]
    rw [Finset.sum_comm]
  rw [hpair,←tsum_monicDegree_divisors_phase d (fun f a => (moebius a : ℂ)*χ (AdjoinRoot.mk C f))]
  have hrow (f : MonicDegree F d) :
      (∑' a : monicDivisors f.val, (moebius a.val : ℂ)*χ (AdjoinRoot.mk C f.val))=
        (if f.val=1 then 1 else 0)*χ (AdjoinRoot.mk C f.val) := by
    rw [tsum_mul_right,tsum_moebius_monicDivisors_complex f.property.1]
  simp_rw [hrow]
  by_cases hd : d=0
  · subst d
    rw [tsum_monicDegree_zero_complex (fun f => (if f=1 then 1 else 0)*χ (AdjoinRoot.mk C f))]
    simp
  · have hne (f : MonicDegree F d) : f.val≠1 := by
      intro hf
      apply hd
      rw [←f.property.2,hf,natDegree_one]
    simp only [hne,hd,ite_false,zero_mul,tsum_zero]

/-- The formal Möbius series is a multiplicative inverse for every quotient character. -/
theorem polynomialMobiusDirichletSeries_mul (C : F[X]) (χ : MulChar (AdjoinRoot C) ℂ) :
    polynomialMobiusDirichletSeries C χ*polynomialDirichletSeries C χ=1 := by
  apply PowerSeries.ext
  intro d
  rw [PowerSeries.coeff_mul,PowerSeries.coeff_one,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k l => PowerSeries.coeff k (polynomialMobiusDirichletSeries C χ)*
        PowerSeries.coeff l (polynomialDirichletSeries C χ)) d]
  exact polynomialMobiusDirichletSeries_convolution C χ d

/-- The character series and its Möbius series multiply to one in either order. -/
theorem polynomialDirichletSeries_mul_mobius (C : F[X]) (χ : MulChar (AdjoinRoot C) ℂ) :
    polynomialDirichletSeries C χ*polynomialMobiusDirichletSeries C χ=1 := by
  rw [mul_comm,polynomialMobiusDirichletSeries_mul]

/-- The Möbius coefficient sums are exactly the coefficients of the reciprocal Dirichlet series. -/
theorem polynomialMobiusDirichletSeries_eq_inv (C : F[X]) (χ : MulChar (AdjoinRoot C) ℂ) :
    polynomialMobiusDirichletSeries C χ=(polynomialDirichletSeries C χ)⁻¹ := by
  symm
  apply (PowerSeries.inv_eq_iff_mul_eq_one (by simp : PowerSeries.constantCoeff (polynomialDirichletSeries C χ)≠0)).mpr
  exact polynomialMobiusDirichletSeries_mul C χ

/-- The inverse-series coefficient formula, with no nonprincipal or analytic hypothesis. -/
theorem coeff_inv_polynomialDirichletSeries (C : F[X]) (χ : MulChar (AdjoinRoot C) ℂ) (j : ℕ) :
    PowerSeries.coeff j ((polynomialDirichletSeries C χ)⁻¹)=
      ∑' f : MonicDegree F j, (moebius f.val : ℂ)*χ (AdjoinRoot.mk C f.val) := by
  rw [←polynomialMobiusDirichletSeries_eq_inv,coeff_polynomialMobiusDirichletSeries]

end
end ChowlaAndTwinPrimeOverFqT
