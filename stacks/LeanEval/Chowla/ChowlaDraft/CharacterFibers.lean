module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.AffineCharacterRestriction
public import LeanEval.Chowla.ChowlaDraft.CRTJacobiConductor
public import LeanEval.Chowla.ChowlaDraft.DerivativeFiberCharacter

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Translated characters on derivative fibers

Defines the residual squarefree modulus `derivativeFiberModulus` left after removing primes dividing the affine multiplier, and shows a fixed derivative fiber has one translated quadratic character and one constant sign (`exists_translated_character_on_derivative_fiber`).
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT

open _root_.Polynomial UniqueFactorizationMonoid
open scoped ChowlaAndTwinPrimeOverFqT

variable {F : Type*} [Field F]

/-- Normalization does not change the full prime support. -/
@[simp] theorem polynomialRadical_normalize (D : F[X]) :
    polynomialRadical (normalize D) = polynomialRadical D := by
  classical
  simp only [polynomialRadical, (associated_normalize D).symm.normalizedFactors_eq]

/-- Normalization does not change the odd prime support. -/
@[simp] theorem oddRadical_normalize (D : F[X]) :
    oddRadical (normalize D) = oddRadical D := by
  classical
  simp only [oddRadical, oddFactorSet, (associated_normalize D).symm.normalizedFactors_eq]

/-- The squarefree modulus left after removing the primes dividing the affine multiplier. -/
noncomputable def derivativeFiberModulus (D M : F[X]) : F[X] :=
  polynomialRadical (normalize D) / gcd (polynomialRadical (normalize D)) M

/-- The residual modulus is monic, squarefree, coprime to the multiplier, and has
no larger degree than the nonzero derivative numerator. -/
theorem derivativeFiberModulus_properties {D : F[X]} (hD : D ≠ 0) (M : F[X]) :
    (derivativeFiberModulus D M).Monic ∧ Squarefree (derivativeFiberModulus D M) ∧
      IsCoprime (derivativeFiberModulus D M) M ∧
      (derivativeFiberModulus D M).natDegree ≤ D.natDegree := by
  classical
  let : GCDMonoid F[X] := polynomialNormalizedGCDMonoid.toGCDMonoid
  refine ⟨monic_div_gcd (monic_polynomialRadical _),
    squarefree_div_gcd (squarefree_polynomialRadical _),
    isCoprime_polynomialRadical_div_gcd _ _, ?_⟩
  exact (natDegree_le_of_dvd (EuclideanDomain.div_dvd_of_dvd (gcd_dvd_left _ _))
    (monic_polynomialRadical _).ne_zero).trans
      ((natDegree_polynomialRadical_le ((monic_normalize hD).ne_zero)).trans_eq
        natDegree_normalize)

variable [Fintype F]

/-- A fixed derivative fiber has one translated quadratic character and one constant
sign. Its principality is exactly the absence of odd prime support outside `M`. -/
theorem exists_translated_character_on_derivative_fiber (hF : ringChar F ≠ 2)
    (a M v : F[X]) (hM : M.Monic) (hcop : IsCoprime M a) (n : ℕ)
    (hD : M^2*v+a.derivative*M-a*M.derivative ≠ 0) :
    ∃ χ : MulChar (F[X] ⧸ Ideal.span
        {derivativeFiberModulus (M^2*v+a.derivative*M-a*M.derivative) M}) ℤ,
      χ.IsQuadratic ∧
      (χ = 1 ↔ oddRadical (normalize (M^2*v+a.derivative*M-a*M.derivative)) ∣ M) ∧
      ∃ w : F[X], ∃ S : ℤ, (S=1 ∨ S = -1) ∧ ∀ g : F[X],
        (a+g*M).Monic → (a+g*M).natDegree=n → g.derivative=v →
        moebius (a+g*M) = S * χ (Ideal.Quotient.mk
          (Ideal.span {derivativeFiberModulus (M^2*v+a.derivative*M-a*M.derivative) M})
          (w+g)) := by
  classical
  let : GCDMonoid F[X] := polynomialNormalizedGCDMonoid.toGCDMonoid
  let D := M^2*v+a.derivative*M-a*M.derivative
  let R := polynomialRadical (normalize D)
  let G := gcd R M
  let E := R / G
  have hR : R.Monic := monic_polynomialRadical _
  have hG : G.Monic := monic_gcd_of_left_ne_zero hR.ne_zero
  have hE : E.Monic := monic_div_gcd hR
  have hprod : G*E = R :=
    EuclideanDomain.mul_div_cancel' (gcd_ne_zero_of_left hR.ne_zero) (gcd_dvd_left R M)
  have hGE : IsCoprime G E :=
    (IsRelPrime.of_squarefree_mul (hprod.symm ▸ squarefree_polynomialRadical _)).isCoprime
  have hEM : IsCoprime E M := isCoprime_polynomialRadical_div_gcd _ _
  have hGa : IsCoprime G a := by
    obtain ⟨k, hk⟩ := gcd_dvd_right R M
    have h := hcop
    rw [hk] at h
    exact h.of_mul_left_left
  let χ0 := radicalJacobiOnProduct (monic_normalize hD) hprod
  have hχ0 : χ0.IsQuadratic := radicalJacobiOnProduct_isQuadratic _ _
  let χ := (polynomialCharacterCRT hGE χ0).2
  have hχ : χ.IsQuadratic := ((polynomialCharacterCRT_isQuadratic_iff hGE χ0).mp hχ0).2
  have hprincipal : χ = 1 ↔ oddRadical (normalize D) ∣ M := by
    rw [show χ = (polynomialCharacterCRT hGE χ0).2 from rfl,
      radicalJacobiOnProduct_snd_eq_one_iff hF _ hG hE hGE hprod]
    exact ⟨fun h => h.trans (gcd_dvd_right R M),
      fun h => dvd_gcd (oddRadical_dvd_polynomialRadical _) h⟩
  obtain ⟨w, S, hS, heval⟩ := affine_character_restriction_of_factors hGE
    (gcd_dvd_right R M) hEM hGa χ0 hχ0
  refine ⟨χ, hχ, hprincipal, w, derivativeFiberSign a M D n * S, ?_, ?_⟩
  · rcases derivativeFiberSign_eq_one_or_neg_one a M hD hcop n with h | h <;>
      rcases hS with hS | hS <;> simp [D, h, hS]
  · intro g hA hdegree hg
    have hraw := moebius_eq_derivativeFiberSign hF a M hM hcop hD g hA hdegree
      (by rw [hg])
    have he := heval g
    rw [radicalJacobiOnProduct_mk] at he
    rw [radicalJacobi_mk] at hraw
    change jacobiSymbol (normalize D) (a+M*g) = S * χ _ at he
    rw [mul_comm M g] at he
    rw [he, ← mul_assoc] at hraw
    exact hraw

omit [Fintype F] in
/-- Distinct summand degrees determine both monicity and the degree of an affine form. -/
theorem monic_affine_natDegree_of_ne {a g M : F[X]} (ha : a.Monic) (hg : g.Monic)
    (hM : M.Monic) {d : ℕ} (hd : g.natDegree=d)
    (hne : a.natDegree ≠ d+M.natDegree) :
    (a+g*M).Monic ∧ (a+g*M).natDegree = max a.natDegree (d+M.natDegree) := by
  have hgm : (g*M).Monic := hg.mul hM
  have hdeg : (g*M).natDegree=d+M.natDegree := by rw [natDegree_mul hg.ne_zero hM.ne_zero, hd]
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hlt' : a.degree < (g*M).degree := by
      rw [degree_eq_natDegree ha.ne_zero, degree_eq_natDegree hgm.ne_zero, hdeg]
      exact_mod_cast hlt
    exact ⟨hgm.add_of_right hlt', by
      rw [natDegree_add_eq_right_of_degree_lt hlt', hdeg, max_eq_right hlt.le]⟩
  · have hlt' : (g*M).degree < a.degree := by
      rw [degree_eq_natDegree ha.ne_zero, degree_eq_natDegree hgm.ne_zero, hdeg]
      exact_mod_cast hlt
    exact ⟨ha.add_of_left hlt', by
      rw [natDegree_add_eq_left_of_degree_lt hlt', max_eq_left hlt.le]⟩

/-- On a monic degree stratum with unequal affine summand degrees, the translated
character and sign depend only on the fixed derivative and affine data. -/
theorem exists_translated_character_on_monic_derivative_fiber (hF : ringChar F ≠ 2)
    (a M v : F[X]) (ha : a.Monic) (hM : M.Monic) (hcop : IsCoprime M a) (d : ℕ)
    (hne : a.natDegree ≠ d+M.natDegree)
    (hD : M^2*v+a.derivative*M-a*M.derivative ≠ 0) :
    ∃ χ : MulChar (F[X] ⧸ Ideal.span
        {derivativeFiberModulus (M^2*v+a.derivative*M-a*M.derivative) M}) ℤ,
      χ.IsQuadratic ∧
      (χ = 1 ↔ oddRadical (normalize (M^2*v+a.derivative*M-a*M.derivative)) ∣ M) ∧
      ∃ w : F[X], ∃ S : ℤ, (S=1 ∨ S = -1) ∧ ∀ g : F[X],
        g.Monic → g.natDegree=d → g.derivative=v →
        moebius (a+g*M) = S * χ (Ideal.Quotient.mk
          (Ideal.span {derivativeFiberModulus (M^2*v+a.derivative*M-a*M.derivative) M})
          (w+g)) := by
  obtain ⟨χ, hχ, hprincipal, w, S, hS, heval⟩ :=
    exists_translated_character_on_derivative_fiber hF a M v hM hcop
      (max a.natDegree (d+M.natDegree)) hD
  refine ⟨χ, hχ, hprincipal, w, S, hS, ?_⟩
  intro g hg hd hv
  have hA := monic_affine_natDegree_of_ne ha hg hM hd hne
  exact heval g hA.1 hA.2 hv

/-- A vanishing derivative numerator contributes zero on each positive monic stratum
with distinct affine summand degrees. -/
theorem moebius_eq_zero_on_monic_derivative_fiber (hF : ringChar F ≠ 2)
    (a M v g : F[X]) (ha : a.Monic) (hM : M.Monic) (hcop : IsCoprime M a)
    {d : ℕ} (hdpos : 0< d) (hg : g.Monic) (hd : g.natDegree=d)
    (hne : a.natDegree ≠ d+M.natDegree) (hv : g.derivative=v)
    (hD : M^2*v+a.derivative*M-a*M.derivative = 0) :
    moebius (a+g*M) = 0 := by
  have hA := monic_affine_natDegree_of_ne ha hg hM hd hne
  apply moebius_eq_zero_of_affine_derivative_numerator_eq_zero hF a g M hcop hA.1
  · rw [hA.2]
    exact lt_of_lt_of_le (lt_of_lt_of_le hdpos (Nat.le_add_right _ _)) (le_max_right _ _)
  · rwa [hv]

end ChowlaAndTwinPrimeOverFqT
