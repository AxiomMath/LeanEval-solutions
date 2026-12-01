module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.AffineCharacterZero
public import LeanEval.Chowla.ChowlaDraft.CompleteCharacterSums
public import LeanEval.Chowla.ChowlaDraft.DegreeLTResidues
public import LeanEval.Chowla.ChowlaDraft.FiniteCharacterCRT

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-! Character products after removal of one fixed overlap modulus. The quantitative
bounds retain the explicit, presently unproved short-character hypothesis. -/

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial
open scoped BigOperators Classical ChowlaAndTwinPrimeOverFqT

variable {F ι : Type*} [Field F] [Fintype ι]

/-- Arbitrary offsets and a common multiplier yield one shifted residual character,
with a scalar of norm at most one. Zero offsets are retained. -/
theorem exists_restricted_character_product (R : ι → F[X])
    (hR : ∀ i, (R i).Monic) (hs : ∀ i, Squarefree (R i)) (U : F[X])
    (hc : Pairwise (fun i j => IsCoprime (R i / gcd (R i) U) (R j / gcd (R j) U)))
    (χ : ∀ i, MulChar (F[X] ⧸ Ideal.span {R i}) ℤ) (hχ : ∀ i, (χ i).IsQuadratic)
    (w : ι → F[X]) :
    ∃ W : F[X], ∃ S : ℤ, ‖S‖ ≤ 1 ∧ ∀ s : F[X],
      (∏ i, χ i (Ideal.Quotient.mk (Ideal.span {R i}) (w i+U*s))) =
        S * polynomialFiniteCharacter hc
          (fun i => affineResidualCharacter (hR i) (hs i) U (χ i))
          (Ideal.Quotient.mk (Ideal.span {∏ i, R i / gcd (R i) U}) (W+s)) := by
  have hrestr (i : ι) := affine_character_restriction_allow_zero
    (hR i) (hs i) (w i) U (χ i) (hχ i)
  choose w' S hS hz heval using fun i => (hrestr i).2
  obtain ⟨W, hW⟩ := exists_polynomialFiniteCharacter_shift hc
    (fun i => affineResidualCharacter (hR i) (hs i) U (χ i)) w'
  refine ⟨W, ∏ i, S i, ?_, fun s => ?_⟩
  · calc
      ‖∏ i, S i‖ ≤ ∏ i, ‖S i‖ := Finset.norm_prod_le _ _
      _ ≤ ∏ _i : ι, (1 : ℝ) := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (by
        intro i _
        rcases hS i with h | h | h <;> simp [h])
      _ = 1 := by simp
  · simp_rw [heval]
    rw [Finset.prod_mul_distrib, hW]

variable [Fintype F]

/-- Removing a fixed overlap polynomial costs `q^deg U`. A single nonprincipal
residual component suffices for the conditional short-sum bound. -/
theorem norm_tsum_character_product_le_fixed_overlap
    (hbound : QuadraticShortCharacterBound F) {η β : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (hβ : β < 1/2)
    (hscale : Real.exp 1 / η ≤ (Nat.card F : ℝ)^((1 : ℝ)/2-β))
    (R : ι → F[X]) (hR : ∀ i, (R i).Monic) (hs : ∀ i, Squarefree (R i))
    (U : F[X]) (hU : U.Monic)
    (hc : Pairwise (fun i j => IsCoprime (R i / gcd (R i) U) (R j / gcd (R j) U)))
    (χ : ∀ i, MulChar (F[X] ⧸ Ideal.span {R i}) ℤ) (hχ : ∀ i, (χ i).IsQuadratic)
    (hne : ∃ i, affineResidualCharacter (hR i) (hs i) U (χ i) ≠ 1)
    (w : ι → F[X]) (t : ℕ) (ht : U.natDegree ≤ t)
    (hm : η*((∏ i, R i / gcd (R i) U).natDegree : ℝ) ≤ t) :
    ‖∑' s : degreeLT F t,
      ∏ i, χ i (Ideal.Quotient.mk (Ideal.span {R i}) (w i+s.val))‖ ≤
      (Nat.card F : ℝ)^U.natDegree *
        ((Real.sqrt (Nat.card F)+1)*(Nat.card F : ℝ)^((1-β)*(t : ℝ))) := by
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
      exact quadratic_short_character_bound_of_le_all hbound hη hη1 hβ hscale
        (∏ i, E i) hprod hsprod ξ hξ hξne W (t-U.natDegree) t (Nat.sub_le _ _) hm

end ChowlaAndTwinPrimeOverFqT
