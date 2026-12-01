import Mathlib
import LeanEval.Chowla.ChowlaDraft.CanonicalFiberCharacter
import LeanEval.Chowla.ChowlaDraft.FixedModulusDegree
import LeanEval.Chowla.ChowlaDraft.QuadraticCharacterDecay
import LeanEval.Chowla.ChowlaDraft.ResidualConductor
import LeanEval.Chowla.ChowlaDraft.RestrictedCharacterSums

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Good-fiber estimate for generic monic affine pairs

Bounds the Möbius/character sums over a good derivative fiber for arbitrary monic affine pairs, using the fixed overlap modulus and a decay hypothesis (`norm_tsum_moebius_product_good_fiber_generic`).
-/

section

namespace ChowlaAndTwinPrimeOverFqT

open _root_.Polynomial UniqueFactorizationMonoid
open scoped BigOperators Classical ChowlaAndTwinPrimeOverFqT

variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι]

/-- An external degree bound may replace the actual inner interval length after
removing the fixed overlap modulus. The deep estimate remains a hypothesis. -/
theorem norm_tsum_character_product_le_fixed_overlap_of_le_of_decay
    {η β C : ℝ} (hdecay : QuadraticCharacterDecay F η β C)
    (R : ι → F[X]) (hR : ∀ i, (R i).Monic) (hs : ∀ i, Squarefree (R i))
    (U : F[X]) (hU : U.Monic)
    (hc : Pairwise (fun i j => IsCoprime (R i / gcd (R i) U) (R j / gcd (R j) U)))
    (χ : ∀ i, MulChar (F[X] ⧸ Ideal.span {R i}) ℤ) (hχ : ∀ i, (χ i).IsQuadratic)
    (hne : ∃ i, affineResidualCharacter (hR i) (hs i) U (χ i) ≠ 1)
    (w : ι → F[X]) (t T : ℕ) (ht : U.natDegree ≤ t)
    (hT : t-U.natDegree ≤ T)
    (hm : η*((∏ i, R i / gcd (R i) U).natDegree : ℝ) ≤ T) :
    ‖∑' s : degreeLT F t,
      ∏ i, χ i (Ideal.Quotient.mk (Ideal.span {R i}) (w i+s.val))‖ ≤
      (Nat.card F : ℝ)^U.natDegree *
        (C*(Nat.card F : ℝ)^((1-β)*(T : ℝ))) := by
  let E : ι → F[X] := fun i => R i / gcd (R i) U
  let ψ := fun i => affineResidualCharacter (hR i) (hs i) U (χ i)
  let ξ := polynomialFiniteCharacter hc ψ
  have hE (i : ι) : (E i).Monic := monic_div_gcd (hR i)
  have hsE (i : ι) : Squarefree (E i) := squarefree_div_gcd (hs i)
  have hprod : (∏ i, E i).Monic := monic_prod_of_monic _ _ (fun i _ => hE i)
  have hsprod : Squarefree (∏ i, E i) :=
    Finset.squarefree_prod_of_pairwise_isCoprime
      (fun i _ j _ hij => (hc hij).isRelPrime) (fun i _ => hsE i)
  have hψ (i : ι) : (ψ i).IsQuadratic :=
    (affine_character_restriction_allow_zero (hR i) (hs i) 0 U (χ i) (hχ i)).1
  have hξ : ξ.IsQuadratic := polynomialFiniteCharacter_isQuadratic hc ψ hψ
  have hξne : ξ ≠ 1 := by
    obtain ⟨i, hi⟩ := hne
    exact polynomialFiniteCharacter_ne_one_of_factor hc ψ hi
  apply norm_tsum_degreeLT_le_residue_bound hU ht
    (fun f => ∏ i, χ i (Ideal.Quotient.mk (Ideal.span {R i}) (w i+f)))
  intro r
  obtain ⟨W, S, hS, he⟩ := exists_restricted_character_product R hR hs U hc χ hχ
    (fun i => w i+r.val)
  have heq : (∑' s : degreeLT F (t-U.natDegree),
      ∏ i, χ i (Ideal.Quotient.mk (Ideal.span {R i}) (w i+(r.val+U*s.val)))) =
      S * quadraticShortCharacterSum F (∏ i, E i) ξ W (t-U.natDegree) := by
    simp_rw [← add_assoc, he]
    let := Fintype.ofEquiv (Fin (t-U.natDegree) → F)
      (degreeLTEquiv F (t-U.natDegree)).toEquiv.symm
    simp only [quadraticShortCharacterSum, tsum_fintype, Finset.mul_sum]
    rfl
  rw [heq, norm_mul]
  calc
    _ ≤ 1 * ‖quadraticShortCharacterSum F (∏ i, E i) ξ W (t-U.natDegree)‖ :=
      mul_le_mul_of_nonneg_right hS (norm_nonneg _)
    _ ≤ _ := by
      rw [one_mul]
      exact hdecay
        (∏ i, E i) hprod hsprod ξ hξ hξne W (t-U.natDegree) T hT hm

/-- The original API, recovered from its numerical callback. -/
theorem norm_tsum_character_product_le_fixed_overlap_of_le
    (hbound : QuadraticShortCharacterBound F) {η β : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (hβ : β < 1/2)
    (hscale : Real.exp 1 / η ≤ (Nat.card F : ℝ)^((1 : ℝ)/2-β))
    (R : ι → F[X]) (hR : ∀ i, (R i).Monic) (hs : ∀ i, Squarefree (R i))
    (U : F[X]) (hU : U.Monic)
    (hc : Pairwise (fun i j => IsCoprime (R i / gcd (R i) U) (R j / gcd (R j) U)))
    (χ : ∀ i, MulChar (F[X] ⧸ Ideal.span {R i}) ℤ) (hχ : ∀ i, (χ i).IsQuadratic)
    (hne : ∃ i, affineResidualCharacter (hR i) (hs i) U (χ i) ≠ 1)
    (w : ι → F[X]) (t T : ℕ) (ht : U.natDegree ≤ t)
    (hT : t-U.natDegree ≤ T)
    (hm : η*((∏ i, R i / gcd (R i) U).natDegree : ℝ) ≤ T) :
    ‖∑' s : degreeLT F t,
      ∏ i, χ i (Ideal.Quotient.mk (Ideal.span {R i}) (w i+s.val))‖ ≤
      (Nat.card F : ℝ)^U.natDegree *
        ((Real.sqrt (Nat.card F)+1)*(Nat.card F : ℝ)^((1-β)*(T : ℝ))) := by
  exact norm_tsum_character_product_le_fixed_overlap_of_le_of_decay
    (quadraticCharacterDecay_of_shortCharacterBound hbound hη hη1 hβ hscale)
    R hR hs U hU hc χ hχ hne w t T ht hT hm

variable {p : ℕ} [Fact p.Prime] [CharP F p]

/-- A good derivative fiber for arbitrary monic affine pairs. The overlap modulus
is arbitrary subject to residual coprimality; zero derivative numerators vanish. -/
theorem norm_tsum_moebius_product_good_fiber_generic_of_decay {η β C : ℝ} (hC : 0 ≤ C)
    (hdecay : QuadraticCharacterDecay F η β C) (hp : Odd p)
    (i₀ : ι) (a M : ι → F[X]) (ha : ∀ i, (a i).Monic) (hM : ∀ i, (M i).Monic)
    (hcop : ∀ i, IsCoprime (M i) (a i))
    (d : ℕ) (hd : 0 < d) (hgap : ∀ i, (a i).natDegree ≠ d+(M i).natDegree)
    (v : monicDerivativeSet F d) (U : F[X]) (hU : U.Monic)
    (hc : Pairwise (fun i j => IsCoprime
      (derivativeSupport (affineDerivNumerator (a i) (M i) v.val) (M i) /
        gcd (derivativeSupport (affineDerivNumerator (a i) (M i) v.val) (M i)) U)
      (derivativeSupport (affineDerivNumerator (a j) (M j) v.val) (M j) /
        gcd (derivativeSupport (affineDerivNumerator (a j) (M j) v.val) (M j)) U)))
    (T : ℕ) (ht : U.natDegree ≤ (d+p-1)/p) (hT : (d+p-1)/p-U.natDegree ≤ T)
    (hm : (∀ i, affineDerivNumerator (a i) (M i) v.val ≠ 0) →
      η*((∏ i, derivativeSupport (affineDerivNumerator (a i) (M i) v.val) (M i) /
        gcd (derivativeSupport (affineDerivNumerator (a i) (M i) v.val) (M i)) U).natDegree : ℝ) ≤
        T)
    (hgood : ¬ (affineDerivNumerator (a i₀) (M i₀) v.val ≠ 0 ∧
      oddRadical (affineDerivNumerator (a i₀) (M i₀) v.val) ∣ M i₀*U)) :
    ‖∑' s : degreeLT F ((d+p-1)/p),
      ∏ i, moebius (a i+((monicDerivativeRepresentative d v : F[X])+(s : F[X])^p)*(M i))‖ ≤
        (Nat.card F : ℝ)^U.natDegree *
          (C*(Nat.card F : ℝ)^((1-β)*(T : ℝ))) := by
  have hF : ringChar F ≠ 2 := by
    rw [ringChar.eq F p]
    intro h
    rw [h] at hp
    exact (by decide : ¬ Odd (2 : ℕ)) hp
  by_cases hz : ∃ i, affineDerivNumerator (a i) (M i) v.val = 0
  · obtain ⟨i, hi⟩ := hz
    have hzprod (s : degreeLT F ((d+p-1)/p)) :
        (∏ j, moebius (a j+((monicDerivativeRepresentative d v : F[X])+(s : F[X])^p)*(M j))) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      let g := monicDerivativeReconstruct (p := p) d ⟨v, s⟩
      have hzero : (M i)^2*v.val+(a i).derivative*(M i)-a i*(M i).derivative = 0 := by
        rwa [← affineDerivNumerator_eq_expanded]
      exact moebius_eq_zero_on_monic_derivative_fiber hF (a i) (M i) v.val g.val
        (ha i) (hM i) (hcop i) hd g.prop.1 g.prop.2 (hgap i)
        (derivative_monicDerivativeReconstruct d ⟨v, s⟩) hzero
    simp_rw [hzprod]
    rw [tsum_zero, norm_zero]
    positivity
  · have hDall (i : ι) : affineDerivNumerator (a i) (M i) v.val ≠ 0 :=
      fun hi => hz ⟨i, hi⟩
    let D : ι → F[X] := fun i => (M i)^2*v.val+(a i).derivative*(M i)-a i*(M i).derivative
    have hD (i : ι) : D i ≠ 0 := by
      simpa only [D, affineDerivNumerator_eq_expanded] using hDall i
    let R : ι → F[X] := fun i =>
      polynomialRadical (normalize (D i)) / gcd (polynomialRadical (normalize (D i))) (M i)
    let χ : ∀ i, MulChar (F[X] ⧸ Ideal.span {R i}) ℤ := fun i =>
      affineResidualCharacter (monic_polynomialRadical (normalize (D i)))
        (squarefree_polynomialRadical (normalize (D i))) (M i) (radicalJacobi (monic_normalize (hD i)))
    have hR (i : ι) : (R i).Monic := monic_div_gcd (monic_polynomialRadical _)
    have hs (i : ι) : Squarefree (R i) := squarefree_div_gcd (squarefree_polynomialRadical _)
    have hfib (i : ι) := exists_canonical_character_on_monic_derivative_fiber hp
      (a i) (M i) (ha i) (hM i) (hcop i) d (hgap i) v (hD i)
    have hχ (i : ι) : (χ i).IsQuadratic := (hfib i).1
    choose w S hS heval using fun i => (hfib i).2
    have hReq (i : ι) : R i = derivativeSupport (affineDerivNumerator (a i) (M i) v.val) (M i) := by
      change derivativeFiberModulus (D i) (M i) = _
      rw [derivativeFiberModulus_eq_derivativeSupport]
      congr 1
      exact (affineDerivNumerator_eq_expanded (a i) (M i) v.val).symm
    have hres (i : ι) : R i / gcd (R i) U =
        derivativeSupport (affineDerivNumerator (a i) (M i) v.val) (M i) /
        gcd (derivativeSupport (affineDerivNumerator (a i) (M i) v.val) (M i)) U := by
      rw [hReq]
    have hpair : Pairwise (fun i j => IsCoprime (R i / gcd (R i) U) (R j / gcd (R j) U)) := by
      intro i j hij
      rw [hres i, hres j]
      exact hc hij
    have hnot : ¬ oddRadical (normalize (D i₀)) ∣ M i₀*U := by
      rw [oddRadical_normalize]
      intro h
      apply hgood
      refine ⟨hDall i₀, ?_⟩
      rwa [affineDerivNumerator_eq_expanded]
    have hnonprincipal : affineResidualCharacter (hR i₀) (hs i₀) U (χ i₀) ≠ 1 :=
      iteratedAffineResidualCharacter_radicalJacobi_ne_one hF (monic_normalize (hD i₀)) (M i₀) U hnot
    have hm' : η*((∏ i, R i / gcd (R i) U).natDegree : ℝ) ≤ T := by
      simp_rw [hres]
      exact hm hDall
    have hbound' := norm_tsum_character_product_le_fixed_overlap_of_le_of_decay hdecay
      R hR hs U hU hpair χ hχ ⟨i₀, hnonprincipal⟩ w
      ((d+p-1)/p) T ht hT hm'
    have hscalar : ‖∏ i, S i‖ ≤ 1 := by
      calc
        _ ≤ ∏ i, ‖S i‖ := Finset.norm_prod_le _ _
        _ ≤ ∏ _i : ι, (1 : ℝ) := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hS i)
        _ = 1 := by simp
    have heq : (∑' s : degreeLT F ((d+p-1)/p),
        ∏ i, moebius (a i+((monicDerivativeRepresentative d v : F[X])+(s : F[X])^p)*(M i))) =
        (∏ i, S i) * ∑' s : degreeLT F ((d+p-1)/p),
          ∏ i, χ i (Ideal.Quotient.mk (Ideal.span {R i}) (w i+s.val)) := by
      simp_rw [heval, Finset.prod_mul_distrib]
      let := Fintype.ofEquiv (Fin ((d+p-1)/p) → F) (degreeLTEquiv F ((d+p-1)/p)).toEquiv.symm
      simp only [tsum_fintype, Finset.mul_sum]
      rfl
    rw [heq, norm_mul]
    calc
      _ ≤ 1 * ‖∑' s : degreeLT F ((d+p-1)/p),
          ∏ i, χ i (Ideal.Quotient.mk (Ideal.span {R i}) (w i+s.val))‖ :=
        mul_le_mul_of_nonneg_right hscalar (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hbound'

/-- The original good-fiber API, recovered with its original prefactor. -/
theorem norm_tsum_moebius_product_good_fiber_generic (hbound : QuadraticShortCharacterBound F)
    (hp : Odd p) {η β : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hβ : β < 1/2)
    (hscale : Real.exp 1 / η ≤ (Nat.card F : ℝ)^((1 : ℝ)/2-β))
    (i₀ : ι) (a M : ι → F[X]) (ha : ∀ i, (a i).Monic) (hM : ∀ i, (M i).Monic)
    (hcop : ∀ i, IsCoprime (M i) (a i))
    (d : ℕ) (hd : 0 < d) (hgap : ∀ i, (a i).natDegree ≠ d+(M i).natDegree)
    (v : monicDerivativeSet F d) (U : F[X]) (hU : U.Monic)
    (hc : Pairwise (fun i j => IsCoprime
      (derivativeSupport (affineDerivNumerator (a i) (M i) v.val) (M i) /
        gcd (derivativeSupport (affineDerivNumerator (a i) (M i) v.val) (M i)) U)
      (derivativeSupport (affineDerivNumerator (a j) (M j) v.val) (M j) /
        gcd (derivativeSupport (affineDerivNumerator (a j) (M j) v.val) (M j)) U)))
    (T : ℕ) (ht : U.natDegree ≤ (d+p-1)/p) (hT : (d+p-1)/p-U.natDegree ≤ T)
    (hm : (∀ i, affineDerivNumerator (a i) (M i) v.val ≠ 0) →
      η*((∏ i, derivativeSupport (affineDerivNumerator (a i) (M i) v.val) (M i) /
        gcd (derivativeSupport (affineDerivNumerator (a i) (M i) v.val) (M i)) U).natDegree : ℝ) ≤
        T)
    (hgood : ¬ (affineDerivNumerator (a i₀) (M i₀) v.val ≠ 0 ∧
      oddRadical (affineDerivNumerator (a i₀) (M i₀) v.val) ∣ M i₀*U)) :
    ‖∑' s : degreeLT F ((d+p-1)/p),
      ∏ i, moebius (a i+((monicDerivativeRepresentative d v : F[X])+(s : F[X])^p)*(M i))‖ ≤
        (Nat.card F : ℝ)^U.natDegree *
          ((Real.sqrt (Nat.card F)+1)*(Nat.card F : ℝ)^((1-β)*(T : ℝ))) := by
  exact norm_tsum_moebius_product_good_fiber_generic_of_decay (by positivity)
    (quadraticCharacterDecay_of_shortCharacterBound hbound hη hη1 hβ hscale) hp
    i₀ a M ha hM hcop d hd hgap v U hU hc T ht hT hm hgood

end ChowlaAndTwinPrimeOverFqT
