module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryMixedDivisor
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryAtomTensor

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.BoundaryMixedAtomDivisor
open Complex BinaryThetaDivisorCoefficients BoundaryPartialFourierDecomposition

/-- The actual tensor-atom constructor has the two-character divisor value, including
all signed divisors and ramified frequencies. -/
theorem tensor {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b) (hb : 1 < b)
    (κ : DirichletCharacter ℂ a) (hκ : κ.IsPrimitive) (η : DirichletCharacter ℂ b)
    (s : ℂ) (n : ℤ) (hn : n ≠ 0) :
    BoundaryDivisorCoefficient.value (a*b)
      (fun c d => BoundaryAtomTensor.value h (fun cd => axis κ cd.1 cd.2)
        (fun cd => transverse η cd.1 cd.2) (c,d)) s n hn =
      ∑ d ∈ divisors n hn, (↑|(a:ℤ)*d|:ℂ)^(1-2*s) *
        ((κ⁻¹ (n/d : ZMod a) * gaussSum κ ZMod.stdAddChar / (a:ℂ)) *
          η⁻¹ ((a:ℤ)*d : ZMod b)) :=
  BoundaryMixedDivisor.primitive h hb κ hκ η s n hn

/-- Separate the constant Gauss and local cross-modulus factors from the genuine
signed two-character convolution. No division by character values is used. -/
theorem factored {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b) (hb : 1 < b)
    (κ : DirichletCharacter ℂ a) (hκ : κ.IsPrimitive) (η : DirichletCharacter ℂ b)
    (s : ℂ) (n : ℤ) (hn : n ≠ 0) :
    BoundaryDivisorCoefficient.value (a*b)
      (fun c d => BoundaryAtomTensor.value h (fun cd => axis κ cd.1 cd.2)
        (fun cd => transverse η cd.1 cd.2) (c,d)) s n hn =
      (gaussSum κ ZMod.stdAddChar / (a:ℂ) * η⁻¹ (a : ZMod b)) *
        ∑ d ∈ divisors n hn, (↑|(a:ℤ)*d|:ℂ)^(1-2*s) *
          κ⁻¹ (n/d : ZMod a) * η⁻¹ (d : ZMod b) := by
  rw [tensor h hb κ hκ η s n hn, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  simp only [Int.cast_natCast, map_mul]
  ring

end DirichletWeylBound.BoundaryMixedAtomDivisor
