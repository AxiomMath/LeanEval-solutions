module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryDivisorCoefficient
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryAtomTensor
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryPartialFourierCRT

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.BoundaryDivisorCRT
open Complex BinaryThetaDivisorCoefficients CompleteCharacterSumCRT

/-- A tensor atom contributes the signed divisor sum of two exact local Fourier factors.
The inverse cross-modulus scales remain explicit and no coprimality of n with the modulus is used. -/
theorem tensor {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b)
    (A : ZMod a × ZMod a → ℂ) (B : ZMod b × ZMod b → ℂ)
    (s : ℂ) (n : ℤ) (hn : n ≠ 0) :
    let e := ZMod.chineseRemainder h
    BoundaryDivisorCoefficient.value (a*b) (fun c d => BoundaryAtomTensor.value h A B (c,d)) s n hn =
    ∑ c ∈ divisors (n*((a*b:ℕ):ℤ)) (mul_ne_zero hn (by exact_mod_cast NeZero.ne (a*b))),
      (↑|c| : ℂ)^(1-2*s) *
        (BoundaryPartialFourier.value a (fun c d => A (c,d)) (e (c : ZMod (a*b))).1
          ((↑(leftCrossUnit h)⁻¹ : ZMod a) * (e (-(n*((a*b:ℕ):ℤ)/c) : ZMod (a*b))).1) *
         BoundaryPartialFourier.value b (fun c d => B (c,d)) (e (c : ZMod (a*b))).2
          ((↑(rightCrossUnit h)⁻¹ : ZMod b) * (e (-(n*((a*b:ℕ):ℤ)/c) : ZMod (a*b))).2)) := by
  dsimp only
  unfold BoundaryDivisorCoefficient.value
  apply Finset.sum_congr rfl
  intro c _
  congr 1
  exact BoundaryPartialFourierCRT.tensor h (fun c d => A (c,d)) (fun c d => B (c,d)) _ _

end DirichletWeylBound.BoundaryDivisorCRT
