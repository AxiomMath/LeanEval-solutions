import Mathlib
import LeanEval.Chowla.ChowlaDraft.PrimeProgressionCoefficients
import LeanEval.Chowla.ChowlaDraft.VaughanMobius

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

section

/-!
# Möbius convolution on supported polynomials

Möbius inversion of the monic-divisor sum for real weights, and the expression of coprimality removal as a convolution over polynomials supported on the primes of the removed modulus.
-/

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial UniqueFactorizationMonoid
open scoped Polynomial BigOperators Classical
variable {F : Type*} [Field F]

/-- A real-weighted version of the monic Möbius divisor row. -/
theorem tsum_moebius_product_divisor_row_real {f : F[X]} (hf : f.Monic)
    (g : monicDivisors f) :
    (∑' h : monicDivisors f, if g.val*h.val∣f then (moebius h.val : ℝ) else 0) =
      if g.val=f then 1 else 0 := by
  let := finite_monicDivisors_of_ne_zero hf.ne_zero
  let := Fintype.ofFinite (monicDivisors f)
  have he := congrArg (fun z : ℤ => (z : ℝ)) (tsum_moebius_product_divisor_row hf g)
  simpa only [tsum_fintype,Int.cast_sum,Int.cast_ite,Int.cast_one,Int.cast_zero] using he

/-- Möbius convolution inverts the monic-divisor sum for every real weight. -/
theorem tsum_moebius_mul_divisorSum {f : F[X]} (hf : f.Monic) (w : F[X] → ℝ) :
    (∑' h : monicDivisors f, (moebius h.val : ℝ)*
      ∑' g : monicDivisors (monicDivisorComplement hf h).val, w g.val) = w f := by
  let := finite_monicDivisors_of_ne_zero hf.ne_zero
  let := Fintype.ofFinite (monicDivisors f)
  have hfiber (h : monicDivisors f) :
      (∑' g : monicDivisors (monicDivisorComplement hf h).val, w g.val) =
        ∑' g : monicDivisors f, if h.val*g.val∣f then w g.val else 0 := by
    calc
      _ = ∑' g : {g : monicDivisors f // h.val*g.val∣f}, w g.val.val :=
        ((monicProductDivisorFiberEquiv hf h).tsum_eq (fun g => w g.val)).symm
      _ = _ := tsum_subtype {g : monicDivisors f | h.val*g.val∣f} (fun g => w g.val)
  simp_rw [hfiber]
  calc
    _ = ∑' g : monicDivisors f, w g.val*
        ∑' h : monicDivisors f, if g.val*h.val∣f then (moebius h.val : ℝ) else 0 := by
      simp only [tsum_fintype,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro g _
      apply Finset.sum_congr rfl
      intro h _
      simp only [mul_ite,ite_mul,mul_zero,zero_mul,mul_comm]
    _ = ∑' g : monicDivisors f, if g.val=f then w g.val else 0 := by
      simp_rw [tsum_moebius_product_divisor_row_real hf,mul_ite,mul_one,mul_zero]
    _ = _ := by
      let top : monicDivisors f := ⟨f,hf,dvd_rfl⟩
      have ht (g : monicDivisors f) : g.val=f ↔ g=top := by
        change g.val=top.val ↔ g=top
        exact Subtype.ext_iff.symm
      simp only [tsum_fintype,ht,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      rfl

/-- Coprimality removal is a supported-polynomial convolution, retaining every
prime-power multiplicity on the removed modulus. -/
theorem coprime_moebius_eq_supported_convolution {f : F[X]} (hf : f.Monic) (N : F[X]) :
    (if IsCoprime f N then (moebius f : ℝ) else 0) =
      ∑' h : monicDivisors f, (moebius h.val : ℝ)*
        (if ∀ P ∈ (normalizedFactors (f/h.val)).toFinset, P∣N then 1 else 0) := by
  have hs (g : F[X]) (hg : g.Monic) :
      (∑' D : monicDivisors g, if IsCoprime D.val N then (moebius D.val : ℝ) else 0) =
        if ∀ P ∈ (normalizedFactors g).toFinset, P∣N then 1 else 0 := by
    rw [tsum_coprime_moebius_divisors hg,Finset.prod_ite_zero]
    simp
  have he := tsum_moebius_mul_divisorSum hf (fun D => if IsCoprime D N then (moebius D : ℝ) else 0)
  rw [← he]
  apply tsum_congr
  intro h
  rw [hs _ (monicDivisorComplement hf h).property.1]
  rfl

/-- The equivalent form labels the supported factor itself, as in conductor descent. -/
theorem coprime_moebius_eq_supported_divisor_sum {f : F[X]} (hf : f.Monic) (N : F[X]) :
    (if IsCoprime f N then (moebius f : ℝ) else 0) =
      ∑' D : monicDivisors f,
        if ∀ P ∈ (normalizedFactors D.val).toFinset, P∣N
        then (moebius (f/D.val) : ℝ) else 0 := by
  rw [coprime_moebius_eq_supported_convolution hf N]
  have he := (monicDivisorComplementEquiv hf).tsum_eq (fun D : monicDivisors f =>
    if ∀ P ∈ (normalizedFactors D.val).toFinset, P∣N then (moebius (f/D.val) : ℝ) else 0)
  rw [← he]
  apply tsum_congr
  intro h
  change _ = if ∀ P ∈ (normalizedFactors (monicDivisorComplement hf h).val).toFinset, P∣N
    then (moebius (monicDivisorComplement hf (monicDivisorComplement hf h)).val : ℝ) else 0
  rw [monicDivisorComplement_involutive hf h]
  change _ = if ∀ P ∈ (normalizedFactors (f/h.val)).toFinset, P∣N then (moebius h.val : ℝ) else 0
  split_ifs <;> simp

end ChowlaAndTwinPrimeOverFqT
