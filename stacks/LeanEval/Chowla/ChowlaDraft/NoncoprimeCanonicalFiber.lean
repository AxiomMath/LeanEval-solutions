import Mathlib
import LeanEval.Chowla.ChowlaDraft.AffineCharacterZero
import LeanEval.Chowla.ChowlaDraft.CharacterFibers
import LeanEval.Chowla.ChowlaDraft.CharacterFrobeniusShift
import LeanEval.Chowla.ChowlaDraft.MonicDerivativeFibers
import LeanEval.Chowla.ChowlaDraft.NoncoprimeMobiusReduction
import LeanEval.Chowla.ChowlaDraft.PrincipalCharacterInflation

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

section

/-! Canonical derivative-fiber characters with a squarefree common affine factor. -/

namespace ChowlaAndTwinPrimeOverFqT

open _root_.Polynomial UniqueFactorizationMonoid

open scoped ChowlaAndTwinPrimeOverFqT Classical

variable {F : Type*} [Field F]

/-- The raw Jacobi modulus enlarged by the prime restrictions of the common factor. -/
noncomputable def noncoprimeFiberFullModulus (B T : F[X]) : F[X] :=
  polynomialRadical (normalize T) * (B / gcd B (polynomialRadical (normalize T)))

/-- The enlarged raw modulus is monic and squarefree. -/
theorem noncoprimeFiberFullModulus_properties {B : F[X]}
    (hB : B.Monic) (hsB : Squarefree B) (T : F[X]) :
    (noncoprimeFiberFullModulus B T).Monic ∧
      Squarefree (noncoprimeFiberFullModulus B T) := by
  obtain ⟨_, _, _, hm, hs, _⟩ := principalCharacterInflation_modulus_properties hB hsB
    (monic_polynomialRadical (normalize T)) (squarefree_polynomialRadical (normalize T))
  exact ⟨hm, hs⟩

/-- Inflation adds at most the degree of the common factor to the raw derivative modulus. -/
theorem natDegree_noncoprimeFiberFullModulus_le {B T : F[X]}
    (hB : B.Monic) (hsB : Squarefree B) (hT : T ≠ 0) :
    (noncoprimeFiberFullModulus B T).natDegree ≤ T.natDegree+B.natDegree := by
  obtain ⟨_, _, _, _, _, hd⟩ := principalCharacterInflation_modulus_properties hB hsB
    (monic_polynomialRadical (normalize T)) (squarefree_polynomialRadical (normalize T))
  have hrad : (polynomialRadical (normalize T)).natDegree ≤ T.natDegree := by
    simpa only [Polynomial.natDegree_normalize] using
      natDegree_polynomialRadical_le (monic_normalize hT).ne_zero
  exact hd.trans (Nat.add_le_add_right hrad _)

/-- Removing the affine multiplier leaves a monic squarefree modulus, coprime to
that multiplier, with the same degree bound. -/
theorem noncoprimeFiberResidualModulus_properties {B T : F[X]}
    (hB : B.Monic) (hsB : Squarefree B) (hT : T ≠ 0) (M : F[X]) :
    (noncoprimeFiberFullModulus B T / gcd (noncoprimeFiberFullModulus B T) M).Monic ∧
      Squarefree (noncoprimeFiberFullModulus B T / gcd (noncoprimeFiberFullModulus B T) M) ∧
      IsCoprime (noncoprimeFiberFullModulus B T / gcd (noncoprimeFiberFullModulus B T) M) M ∧
      (noncoprimeFiberFullModulus B T / gcd (noncoprimeFiberFullModulus B T) M).natDegree ≤
        T.natDegree+B.natDegree := by
  obtain ⟨hm, hs⟩ := noncoprimeFiberFullModulus_properties hB hsB T
  refine ⟨monic_div_gcd hm, squarefree_div_gcd hs,
    isCoprime_div_gcd_of_squarefree hm.ne_zero hs, ?_⟩
  exact (Polynomial.natDegree_le_of_dvd
    (EuclideanDomain.div_dvd_of_dvd (gcd_dvd_left _ M)) hm.ne_zero).trans
      (natDegree_noncoprimeFiberFullModulus_le hB hsB hT)

variable [Fintype F]

/-- The specific residual character obtained by inflating before affine restriction. -/
noncomputable def noncoprimeFiberCharacter {B : F[X]} (hB : B.Monic)
    (hsB : Squarefree B) (M : F[X]) {T : F[X]} (hT : T ≠ 0) :
    MulChar (F[X] ⧸ Ideal.span
      {noncoprimeFiberFullModulus B T / gcd (noncoprimeFiberFullModulus B T) M}) ℤ :=
  affineResidualCharacter (noncoprimeFiberFullModulus_properties hB hsB T).1
    (noncoprimeFiberFullModulus_properties hB hsB T).2 M
    (principalCharacterInflation hB hsB (polynomialRadical (normalize T))
      (radicalJacobi (monic_normalize hT)))

/-- On a derivative fiber the common factor is retained in the canonical inflated
character before the affine change of variable is made. -/
theorem exists_noncoprime_canonical_character_on_derivative_fiber
    (hF : ringChar F ≠ 2) {B : F[X]} (hB : B.Monic) (hsB : Squarefree B)
    (a M v : F[X]) (hM : M.Monic) (hcop : IsCoprime M a) (n : ℕ)
    (hT : M^2*v+a.derivative*M-a*M.derivative ≠ 0) :
    let T := M^2*v+a.derivative*M-a*M.derivative
    let χ₁ := noncoprimeFiberCharacter hB hsB M hT
    χ₁.IsQuadratic ∧ ∃ w : F[X], ∃ S : ℤ, ‖S‖ ≤ 1 ∧ ∀ g : F[X],
      (a+g*M).Monic → (a+g*M).natDegree=n → g.derivative=v →
        moebius (B*(a+g*M)) = S * χ₁
          (Ideal.Quotient.mk (Ideal.span
            {noncoprimeFiberFullModulus B T / gcd (noncoprimeFiberFullModulus B T) M}) (w+g)) := by
  let T := M^2*v+a.derivative*M-a*M.derivative
  let R := noncoprimeFiberFullModulus B T
  let hR := (noncoprimeFiberFullModulus_properties hB hsB T).1
  let hsR := (noncoprimeFiberFullModulus_properties hB hsB T).2
  let χ₀ : MulChar (F[X] ⧸ Ideal.span {R}) ℤ :=
    principalCharacterInflation hB hsB (polynomialRadical (normalize T))
      (radicalJacobi (monic_normalize hT))
  have hχ₀ : χ₀.IsQuadratic :=
    principalCharacterInflationOfCoprime_isQuadratic _ _ (radicalJacobi_isQuadratic _)
  obtain ⟨hχ, w, S, hS, _, heval⟩ :=
    affine_character_restriction_allow_zero hR hsR a M χ₀ hχ₀
  refine ⟨hχ, w, moebius B * derivativeFiberSign a M T n * S, ?_, ?_⟩
  · have hBnorm : ‖moebius B‖ = 1 := by rw [hsB.moebius_eq]; simp
    have hraw : ‖derivativeFiberSign a M T n‖ = 1 := by
      have hsign : derivativeFiberSign a M T n = 1 ∨ derivativeFiberSign a M T n = -1 :=
        derivativeFiberSign_eq_one_or_neg_one a M hT hcop n
      rcases hsign with h | h <;> simp [h]
    have hnorm : ‖S‖ ≤ 1 := by rcases hS with h | h | h <;> simp [h]
    rw [norm_mul, norm_mul, hBnorm, hraw, one_mul, one_mul]
    exact hnorm
  · intro g hA hdegree hg
    have hraw := moebius_eq_derivativeFiberSign hF a M hM hcop hT g hA hdegree (by rw [hg])
    have he := heval g
    rw [mul_comm M g] at he
    have hm : moebius (B*(a+g*M)) = moebius B * moebius (a+g*M) *
        (1 : MulChar (F[X] ⧸ Ideal.span {B}) ℤ)
          (Ideal.Quotient.mk (Ideal.span {B}) (a+g*M)) := by
      rw [show B*(a+g*M) = B*a+g*(B*M) by ring]
      exact moebius_affine_common_factor B a M g
    let z : ℤ := radicalJacobi (monic_normalize hT)
      (Ideal.Quotient.mk (Ideal.span {polynomialRadical (normalize T)}) (a+g*M))
    let b : ℤ := (1 : MulChar (F[X] ⧸ Ideal.span {B}) ℤ)
      (Ideal.Quotient.mk (Ideal.span {B}) (a+g*M))
    have hr : moebius (a+g*M) = derivativeFiberSign a M T n * z := hraw
    have hi : χ₀ (Ideal.Quotient.mk (Ideal.span {R}) (a+g*M)) = z*b :=
      principalCharacterInflation_eval hB hsB (polynomialRadical (normalize T))
        (radicalJacobi (monic_normalize hT)) (a+g*M)
    have hstep : moebius (B*(a+g*M)) = (moebius B * derivativeFiberSign a M T n) *
        χ₀ (Ideal.Quotient.mk (Ideal.span {R}) (a+g*M)) := by
      calc
        moebius (B*(a+g*M)) = moebius B * moebius (a+g*M) * b := hm
        _ = moebius B * (derivativeFiberSign a M T n * z) * b :=
          congrArg (fun x : ℤ ↦ moebius B * x * b) hr
        _ = (moebius B * derivativeFiberSign a M T n) * (z*b) := by ring
        _ = _ := congrArg (fun x : ℤ ↦ (moebius B * derivativeFiberSign a M T n) * x) hi.symm
    exact hstep.trans ((congrArg
      (fun x : ℤ ↦ (moebius B * derivativeFiberSign a M T n) * x) he).trans
        (mul_assoc _ _ _).symm)

variable {p : ℕ} [Fact p.Prime] [CharP F p]

/-- The monic derivative-fiber formula for a noncoprime affine family, with the
canonical inflated residual character and a linear Frobenius parameter. -/
theorem exists_noncoprime_canonical_character_on_monic_derivative_fiber (hp : Odd p)
    {B : F[X]} (hB : B.Monic) (hsB : Squarefree B)
    (a M : F[X]) (ha : a.Monic) (hM : M.Monic) (hcop : IsCoprime M a)
    (d : ℕ) (hne : a.natDegree ≠ d+M.natDegree) (v : monicDerivativeSet F d)
    (hT : M^2*(v : F[X])+a.derivative*M-a*M.derivative ≠ 0) :
    let T := M^2*(v : F[X])+a.derivative*M-a*M.derivative
    let χ₁ := noncoprimeFiberCharacter hB hsB M hT
    χ₁.IsQuadratic ∧ ∃ w : F[X], ∃ S : ℤ, ‖S‖ ≤ 1 ∧
      ∀ s : degreeLT F ((d+p-1)/p),
        moebius (B*(a+((monicDerivativeRepresentative d v : F[X])+(s : F[X])^p)*M)) =
          S * χ₁ (Ideal.Quotient.mk (Ideal.span
            {noncoprimeFiberFullModulus B T / gcd (noncoprimeFiberFullModulus B T) M})
              (w+(s : F[X]))) := by
  have hF : ringChar F ≠ 2 := by
    rw [ringChar.eq F p]
    intro h
    rw [h] at hp
    exact (by decide : ¬ Odd (2 : ℕ)) hp
  let T := M^2*(v : F[X])+a.derivative*M-a*M.derivative
  let χ₁ := noncoprimeFiberCharacter hB hsB M hT
  obtain ⟨hχ, w₀, S, hS, heval⟩ :=
    exists_noncoprime_canonical_character_on_derivative_fiber hF hB hsB
      a M v.val hM hcop (max a.natDegree (d+M.natDegree)) hT
  have hsquare : Squarefree
      (noncoprimeFiberFullModulus B T / gcd (noncoprimeFiberFullModulus B T) M) :=
    squarefree_div_gcd (noncoprimeFiberFullModulus_properties hB hsB T).2
  obtain ⟨w, hw⟩ := exists_quadratic_character_frobenius_shift (p := p)
    hsquare hp χ₁ hχ (w₀+(monicDerivativeRepresentative d v : F[X]))
  refine ⟨hχ, w, S, hS, ?_⟩
  intro s
  let g := monicDerivativeReconstruct (p := p) d ⟨v, s⟩
  have hA := monic_affine_natDegree_of_ne ha g.prop.1 hM g.prop.2 hne
  have hg : (g : F[X]).derivative = (v : F[X]) :=
    derivative_monicDerivativeReconstruct d ⟨v, s⟩
  have he := heval g.val hA.1 hA.2 hg
  change moebius (B*(a+((monicDerivativeRepresentative d v : F[X])+(s : F[X])^p)*M)) =
    S * χ₁ (Ideal.Quotient.mk (Ideal.span
      {noncoprimeFiberFullModulus B T / gcd (noncoprimeFiberFullModulus B T) M})
        (w₀+((monicDerivativeRepresentative d v : F[X])+(s : F[X])^p))) at he
  rw [← add_assoc, hw s.val] at he
  exact he

end ChowlaAndTwinPrimeOverFqT
