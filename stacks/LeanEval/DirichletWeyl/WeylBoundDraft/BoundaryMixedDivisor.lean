module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryMixedFourier
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryDivisorCoefficient
public import LeanEval.DirichletWeyl.WeylBoundDraft.SignedDivisorReindex
public import Mathlib.NumberTheory.DirichletCharacter.GaussSum

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.BoundaryMixedDivisor
open Complex BinaryThetaDivisorCoefficients

/-- Exact integral quotient on a signed divisor; all negative divisors are retained. -/
theorem quotient {n b d : ℤ} (hb : b ≠ 0) (hn : n ≠ 0) (hd : d ∣ n) :
    (n*b/d)/b = n/d := by
  have hd0 : d ≠ 0 := by
    intro h
    subst d
    exact hn (zero_dvd_iff.mp hd)
  obtain ⟨e,rfl⟩ := hd
  rw [mul_assoc, Int.mul_ediv_cancel_left _ hd0,
    Int.mul_ediv_cancel _ hb, Int.mul_ediv_cancel_left _ hd0]

/-- The mixed CRT row gives the exact two-character signed divisor convolution.
No assumption that n is coprime to the conductor is imposed. -/
theorem primitive {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b) (hb : 1 < b)
    (κ : DirichletCharacter ℂ a) (hκ : κ.IsPrimitive) (η : DirichletCharacter ℂ b)
    (s : ℂ) (n : ℤ) (hn : n ≠ 0) :
    BoundaryDivisorCoefficient.value (a*b) (BoundaryMixedFourier.row h κ η) s n hn =
      ∑ d ∈ divisors n hn, (↑|(a:ℤ)*d|:ℂ)^(1-2*s) *
        ((κ⁻¹ (n/d : ZMod a) * gaussSum κ ZMod.stdAddChar / (a:ℂ)) *
          η⁻¹ ((a:ℤ)*d : ZMod b)) := by
  classical
  have ha0 : (a : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne a
  have hb0 : (b : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne b
  have hap : (0:ℤ) < a := by exact_mod_cast NeZero.pos a
  have hnab : n*(a*b:ℕ) = (n*(b:ℤ))*(a:ℤ) := by push_cast; ring
  unfold BoundaryDivisorCoefficient.value
  simp only [Int.cast_neg]
  simp_rw [BoundaryMixedFourier.negative_frequency h hb]
  simp only [mul_ite, mul_zero]
  simp only [hnab]
  rw [SignedDivisorReindex.sum_multiples (n*(b:ℤ)) (a:ℤ) (mul_ne_zero hn hb0) ha0]
  simp only [mul_comm (n*(b:ℤ)) (a:ℤ), Int.mul_ediv_mul_of_pos _ _ hap]
  rw [SignedDivisorReindex.sum_frequency n (b:ℤ) hn hb0]
  apply Finset.sum_congr rfl
  intro d hd
  rw [quotient hb0 hn ((mem_divisors _ _ _).mp hd),
    gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hκ]
  simp only [Int.cast_mul]

end DirichletWeylBound.BoundaryMixedDivisor
