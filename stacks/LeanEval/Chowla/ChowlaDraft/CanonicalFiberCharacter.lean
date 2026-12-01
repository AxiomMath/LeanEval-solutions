import Mathlib
import LeanEval.Chowla.ChowlaDraft.AffineCharacterZero
import LeanEval.Chowla.ChowlaDraft.CharacterFibers
import LeanEval.Chowla.ChowlaDraft.CharacterFrobeniusShift
import LeanEval.Chowla.ChowlaDraft.MonicDerivativeFibers

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Canonical characters on derivative fibers

On a fixed derivative fiber the Möbius function is given by a linear-parameter formula using the canonical residual Jacobi character, for general and monic fibers.
-/

section

namespace ChowlaAndTwinPrimeOverFqT

open _root_.Polynomial UniqueFactorizationMonoid
open scoped ChowlaAndTwinPrimeOverFqT Classical

variable {F : Type*} [Field F] [Fintype F]

/-- The translated fiber formula retains the canonical residual Jacobi character,
so a later restriction can use its exact conductor. -/
theorem exists_canonical_character_on_derivative_fiber (hF : ringChar F ≠ 2)
    (a M v : F[X]) (hM : M.Monic) (hcop : IsCoprime M a) (n : ℕ)
    (hD : M^2*v+a.derivative*M-a*M.derivative ≠ 0) :
    let D := M^2*v+a.derivative*M-a*M.derivative
    let χ₁ := affineResidualCharacter (monic_polynomialRadical (normalize D))
      (squarefree_polynomialRadical (normalize D)) M (radicalJacobi (monic_normalize hD))
    χ₁.IsQuadratic ∧ ∃ w : F[X], ∃ S : ℤ, ‖S‖ ≤ 1 ∧ ∀ g : F[X],
      (a+g*M).Monic → (a+g*M).natDegree=n → g.derivative=v →
        moebius (a+g*M) = S * χ₁
          (Ideal.Quotient.mk (Ideal.span {polynomialRadical (normalize D) / gcd (polynomialRadical (normalize D)) M}) (w+g)) := by
  let D := M^2*v+a.derivative*M-a*M.derivative
  let hR := monic_polynomialRadical (normalize D)
  let hs := squarefree_polynomialRadical (normalize D)
  let χ₀ := radicalJacobi (monic_normalize hD)
  obtain ⟨hχ, w, S, hS, _, heval⟩ := affine_character_restriction_allow_zero hR hs a M
    χ₀ (radicalJacobi_isQuadratic _)
  refine ⟨hχ, w, derivativeFiberSign a M D n * S, ?_, ?_⟩
  · have hraw : ‖derivativeFiberSign a M D n‖ = 1 := by
      have hsign : derivativeFiberSign a M D n = 1 ∨ derivativeFiberSign a M D n = -1 :=
        derivativeFiberSign_eq_one_or_neg_one a M hD hcop n
      rcases hsign with h | h <;> simp [h]
    have hnorm : ‖S‖ ≤ 1 := by rcases hS with h | h | h <;> simp [h]
    rw [norm_mul, hraw, one_mul]
    exact hnorm
  · intro g hA hdegree hg
    have hraw := moebius_eq_derivativeFiberSign hF a M hM hcop hD g hA hdegree (by rw [hg])
    have he := heval g
    rw [mul_comm M g] at he
    rw [he, ← mul_assoc] at hraw
    exact hraw

variable {p : ℕ} [Fact p.Prime] [CharP F p]

/-- Each monic derivative fiber has a linear-parameter formula using exactly the
canonical character left after removing the affine multiplier. -/
theorem exists_canonical_character_on_monic_derivative_fiber (hp : Odd p)
    (a M : F[X]) (ha : a.Monic) (hM : M.Monic) (hcop : IsCoprime M a)
    (d : ℕ) (hne : a.natDegree ≠ d+M.natDegree) (v : monicDerivativeSet F d)
    (hD : M^2*(v : F[X])+a.derivative*M-a*M.derivative ≠ 0) :
    let D := M^2*(v : F[X])+a.derivative*M-a*M.derivative
    let χ₁ := affineResidualCharacter (monic_polynomialRadical (normalize D))
      (squarefree_polynomialRadical (normalize D)) M (radicalJacobi (monic_normalize hD))
    χ₁.IsQuadratic ∧ ∃ w : F[X], ∃ S : ℤ, ‖S‖ ≤ 1 ∧
      ∀ s : degreeLT F ((d+p-1)/p),
        moebius (a+((monicDerivativeRepresentative d v : F[X])+(s : F[X])^p)*M) =
          S * χ₁ (Ideal.Quotient.mk (Ideal.span {polynomialRadical (normalize D) / gcd (polynomialRadical (normalize D)) M})
            (w+(s : F[X]))) := by
  have hF : ringChar F ≠ 2 := by
    rw [ringChar.eq F p]
    intro h
    rw [h] at hp
    exact (by decide : ¬ Odd (2 : ℕ)) hp
  let D := M^2*(v : F[X])+a.derivative*M-a*M.derivative
  let χ₁ := affineResidualCharacter (monic_polynomialRadical (normalize D))
    (squarefree_polynomialRadical (normalize D)) M (radicalJacobi (monic_normalize hD))
  obtain ⟨hχ, w₀, S, hS, heval⟩ := exists_canonical_character_on_derivative_fiber
    hF a M v.val hM hcop (max a.natDegree (d+M.natDegree)) hD
  have hsquare : Squarefree (polynomialRadical (normalize D) / gcd (polynomialRadical (normalize D)) M) :=
    squarefree_div_gcd (squarefree_polynomialRadical _)
  obtain ⟨w, hw⟩ := exists_quadratic_character_frobenius_shift (p := p)
    hsquare hp χ₁ hχ (w₀+(monicDerivativeRepresentative d v : F[X]))
  refine ⟨hχ, w, S, hS, ?_⟩
  intro s
  let g := monicDerivativeReconstruct (p := p) d ⟨v, s⟩
  have hA := monic_affine_natDegree_of_ne ha g.prop.1 hM g.prop.2 hne
  have hg : (g : F[X]).derivative = (v : F[X]) :=
    derivative_monicDerivativeReconstruct d ⟨v, s⟩
  have he := heval g.val hA.1 hA.2 hg
  change moebius (a+((monicDerivativeRepresentative d v : F[X])+(s : F[X])^p)*M) =
    S * χ₁ (Ideal.Quotient.mk (Ideal.span {polynomialRadical (normalize D) / gcd (polynomialRadical (normalize D)) M})
      (w₀+((monicDerivativeRepresentative d v : F[X])+(s : F[X])^p))) at he
  rw [← add_assoc, hw s.val] at he
  exact he

end ChowlaAndTwinPrimeOverFqT
