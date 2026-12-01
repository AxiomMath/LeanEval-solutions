module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryMixedAtomDivisor
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.BoundaryMixedNormalization
open Complex BinaryThetaDivisorCoefficients BoundaryPartialFourierDecomposition

/-- The absolute-value power along a signed divisor splits off the positive modulus. -/
theorem power (a : ℕ) (d : ℤ) (z : ℂ) :
    (↑|(a:ℤ)*d| : ℂ)^z = (a:ℂ)^z * (↑|d|:ℂ)^z := by
  rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg a), Int.cast_mul, Int.cast_natCast]
  have hh := Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg a : (0:ℝ) ≤ a)
    (Int.cast_nonneg (abs_nonneg d) : (0:ℝ) ≤ (|d|:ℤ)) z
  simpa only [Complex.ofReal_natCast, Complex.ofReal_intCast] using hh

/-- Fully normalized exact arithmetic coefficient of the actual mixed CRT tensor atom. -/
theorem value {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b) (hb : 1 < b)
    (κ : DirichletCharacter ℂ a) (hκ : κ.IsPrimitive) (η : DirichletCharacter ℂ b)
    (s : ℂ) (n : ℤ) (hn : n ≠ 0) :
    BoundaryDivisorCoefficient.value (a*b)
      (fun c d => BoundaryAtomTensor.value h (fun cd => axis κ cd.1 cd.2)
        (fun cd => transverse η cd.1 cd.2) (c,d)) s n hn =
      ((a:ℂ)^(1-2*s) * (gaussSum κ ZMod.stdAddChar / (a:ℂ)) * η⁻¹ (a : ZMod b)) *
        ∑ d ∈ divisors n hn, (↑|d|:ℂ)^(1-2*s) *
          κ⁻¹ (n/d : ZMod a) * η⁻¹ (d : ZMod b) := by
  rw [BoundaryMixedAtomDivisor.factored h hb κ hκ η s n hn]
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [power]
  ring

end DirichletWeylBound.BoundaryMixedNormalization
