import Mathlib
import LeanEval.Chowla.ChowlaDraft.GenericAffineGoodFiber
import LeanEval.Chowla.ChowlaDraft.NoncoprimeCanonicalFiber
import LeanEval.Chowla.ChowlaDraft.NoncoprimeConductor

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

section

/-! A good-fiber character bound retaining squarefree common affine factors. -/

namespace ChowlaAndTwinPrimeOverFqT

open _root_.Polynomial UniqueFactorizationMonoid

open scoped BigOperators Classical ChowlaAndTwinPrimeOverFqT

variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι]

/-- The canonical inflated character support after removing the affine multiplier. -/
noncomputable def noncoprimeDerivativeSupport (B D M : F[X]) : F[X] :=
  noncoprimeFiberFullModulus B D / gcd (noncoprimeFiberFullModulus B D) M

variable {p : ℕ} [Fact p.Prime] [CharP F p]

/-- A good noncoprime derivative fiber has a character power saving under the deep
short-character hypothesis and explicit residual support and degree conditions.
The constants do not discard the common-factor principal restrictions. -/
theorem norm_tsum_noncoprime_moebius_product_good_fiber_of_decay {η β C : ℝ} (hC : 0 ≤ C)
    (hdecay : QuadraticCharacterDecay F η β C) (hp : Odd p)
    (i₀ : ι) (B a M : ι → F[X])
    (hB : ∀ i, (B i).Monic) (hsB : ∀ i, Squarefree (B i)) (ha : ∀ i, (a i).Monic) (hM : ∀ i, (M i).Monic)
    (hcop : ∀ i, IsCoprime (M i) (a i))
    (d : ℕ) (hd : 0 < d) (hgap : ∀ i, (a i).natDegree ≠ d+(M i).natDegree)
    (v : monicDerivativeSet F d) (U : F[X]) (hU : U.Monic)
    (hc : Pairwise (fun i j => IsCoprime
      (noncoprimeDerivativeSupport (B i) (affineDerivNumerator (a i) (M i) v.val) (M i) /
        gcd (noncoprimeDerivativeSupport (B i) (affineDerivNumerator (a i) (M i) v.val) (M i)) U)
      (noncoprimeDerivativeSupport (B j) (affineDerivNumerator (a j) (M j) v.val) (M j) /
        gcd (noncoprimeDerivativeSupport (B j) (affineDerivNumerator (a j) (M j) v.val) (M j)) U)))
    (L T : ℕ) (hUL : U.natDegree ≤ L) (hLt : L ≤ (d+p-1)/p) (hT : (d+p-1)/p ≤ T)
    (hm : (∀ i, affineDerivNumerator (a i) (M i) v.val ≠ 0) →
      η*((∏ i, noncoprimeDerivativeSupport (B i) (affineDerivNumerator (a i) (M i) v.val) (M i) /
        gcd (noncoprimeDerivativeSupport (B i) (affineDerivNumerator (a i) (M i) v.val) (M i)) U).natDegree : ℝ) ≤
        T)
    (hgood : ¬ (affineDerivNumerator (a i₀) (M i₀) v.val ≠ 0 ∧
      oddRadical (affineDerivNumerator (a i₀) (M i₀) v.val) ∣ M i₀*U)) :
    ‖∑' s : degreeLT F ((d+p-1)/p),
      ∏ i, moebius (B i*(a i+((monicDerivativeRepresentative d v : F[X])+(s : F[X])^p)*(M i)))‖ ≤
        (Nat.card F : ℝ)^L *
          (C*(Nat.card F : ℝ)^((1-β)*(T : ℝ))) := by
  have hF : ringChar F ≠ 2 := by
    rw [ringChar.eq F p]
    intro h
    rw [h] at hp
    exact (by decide : ¬ Odd (2 : ℕ)) hp
  by_cases hz : ∃ i, affineDerivNumerator (a i) (M i) v.val = 0
  · obtain ⟨i, hi⟩ := hz
    have hzprod (s : degreeLT F ((d+p-1)/p)) :
        (∏ j, moebius (B j*(a j+((monicDerivativeRepresentative d v : F[X])+(s : F[X])^p)*(M j)))) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      let g := monicDerivativeReconstruct (p := p) d ⟨v, s⟩
      have hzero : (M i)^2*v.val+(a i).derivative*(M i)-a i*(M i).derivative = 0 := by
        rwa [← affineDerivNumerator_eq_expanded]
      have hzμ := moebius_eq_zero_on_monic_derivative_fiber hF (a i) (M i) v.val g.val
        (ha i) (hM i) (hcop i) hd g.prop.1 g.prop.2 (hgap i)
        (derivative_monicDerivativeReconstruct d ⟨v, s⟩) hzero
      change moebius (B i*(a i+g.val*M i)) = 0
      rw [moebius_mul_eq_ite_coprime, hzμ, mul_zero, ite_self]
    simp_rw [hzprod]
    rw [tsum_zero, norm_zero]
    positivity
  · have hDall (i : ι) : affineDerivNumerator (a i) (M i) v.val ≠ 0 :=
      fun hi => hz ⟨i, hi⟩
    let D : ι → F[X] := fun i => (M i)^2*v.val+(a i).derivative*(M i)-a i*(M i).derivative
    have hD (i : ι) : D i ≠ 0 := by
      simpa only [D, affineDerivNumerator_eq_expanded] using hDall i
    let R : ι → F[X] := fun i =>
      noncoprimeDerivativeSupport (B i) (D i) (M i)
    let χ : ∀ i, MulChar (F[X] ⧸ Ideal.span {R i}) ℤ := fun i =>
      noncoprimeFiberCharacter (hB i) (hsB i) (M i) (hD i)
    have hR (i : ι) : (R i).Monic := by
      simp only [R, noncoprimeDerivativeSupport]
      exact monic_div_gcd (noncoprimeFiberFullModulus_properties (hB i) (hsB i) (D i)).1
    have hs (i : ι) : Squarefree (R i) := by
      simp only [R, noncoprimeDerivativeSupport]
      exact squarefree_div_gcd (noncoprimeFiberFullModulus_properties (hB i) (hsB i) (D i)).2
    have hfib (i : ι) := exists_noncoprime_canonical_character_on_monic_derivative_fiber hp (hB i) (hsB i)
      (a i) (M i) (ha i) (hM i) (hcop i) d (hgap i) v (hD i)
    have hχ (i : ι) : (χ i).IsQuadratic := (hfib i).1
    choose w S hS heval using fun i => (hfib i).2
    have hReq (i : ι) : R i = noncoprimeDerivativeSupport (B i) (affineDerivNumerator (a i) (M i) v.val) (M i) := by
      change noncoprimeDerivativeSupport (B i) (D i) (M i) = _
      congr 1
      exact (affineDerivNumerator_eq_expanded (a i) (M i) v.val).symm
    have hres (i : ι) : R i / gcd (R i) U =
        noncoprimeDerivativeSupport (B i) (affineDerivNumerator (a i) (M i) v.val) (M i) /
        gcd (noncoprimeDerivativeSupport (B i) (affineDerivNumerator (a i) (M i) v.val) (M i)) U := by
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
      noncoprimeFiberCharacter_residual_ne_one hF (hB i₀) (hsB i₀) (hD i₀) (M i₀) U hnot
    have hm' : η*((∏ i, R i / gcd (R i) U).natDegree : ℝ) ≤ T := by
      simp_rw [hres]
      exact hm hDall
    have hbound' := norm_tsum_character_product_le_fixed_overlap_of_le_of_decay hdecay
      R hR hs U hU hpair χ hχ ⟨i₀, hnonprincipal⟩ w
      ((d+p-1)/p) T (hUL.trans hLt) ((Nat.sub_le _ _).trans hT) hm'
    have hscalar : ‖∏ i, S i‖ ≤ 1 := by
      calc
        _ ≤ ∏ i, ‖S i‖ := Finset.norm_prod_le _ _
        _ ≤ ∏ _i : ι, (1 : ℝ) := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hS i)
        _ = 1 := by simp
    have heq : (∑' s : degreeLT F ((d+p-1)/p),
        ∏ i, moebius (B i*(a i+((monicDerivativeRepresentative d v : F[X])+(s : F[X])^p)*(M i)))) =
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
      _ ≤ _ := by
        rw [one_mul]
        apply hbound'.trans
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hq : 1 ≤ (Nat.card F : ℝ) := by
          exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.card_pos (α := F)).ne')
        exact pow_le_pow_right₀ hq hUL

/-- Original API with unchanged hypotheses and prefactor. -/
theorem norm_tsum_noncoprime_moebius_product_good_fiber (hbound : QuadraticShortCharacterBound F)
    (hp : Odd p) {η β : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hβ : β < 1/2)
    (hscale : Real.exp 1 / η ≤ (Nat.card F : ℝ)^((1 : ℝ)/2-β))
    (i₀ : ι) (B a M : ι → F[X])
    (hB : ∀ i, (B i).Monic) (hsB : ∀ i, Squarefree (B i)) (ha : ∀ i, (a i).Monic) (hM : ∀ i, (M i).Monic)
    (hcop : ∀ i, IsCoprime (M i) (a i))
    (d : ℕ) (hd : 0 < d) (hgap : ∀ i, (a i).natDegree ≠ d+(M i).natDegree)
    (v : monicDerivativeSet F d) (U : F[X]) (hU : U.Monic)
    (hc : Pairwise (fun i j => IsCoprime
      (noncoprimeDerivativeSupport (B i) (affineDerivNumerator (a i) (M i) v.val) (M i) /
        gcd (noncoprimeDerivativeSupport (B i) (affineDerivNumerator (a i) (M i) v.val) (M i)) U)
      (noncoprimeDerivativeSupport (B j) (affineDerivNumerator (a j) (M j) v.val) (M j) /
        gcd (noncoprimeDerivativeSupport (B j) (affineDerivNumerator (a j) (M j) v.val) (M j)) U)))
    (L T : ℕ) (hUL : U.natDegree ≤ L) (hLt : L ≤ (d+p-1)/p) (hT : (d+p-1)/p ≤ T)
    (hm : (∀ i, affineDerivNumerator (a i) (M i) v.val ≠ 0) →
      η*((∏ i, noncoprimeDerivativeSupport (B i) (affineDerivNumerator (a i) (M i) v.val) (M i) /
        gcd (noncoprimeDerivativeSupport (B i) (affineDerivNumerator (a i) (M i) v.val) (M i)) U).natDegree : ℝ) ≤
        T)
    (hgood : ¬ (affineDerivNumerator (a i₀) (M i₀) v.val ≠ 0 ∧
      oddRadical (affineDerivNumerator (a i₀) (M i₀) v.val) ∣ M i₀*U)) :
    ‖∑' s : degreeLT F ((d+p-1)/p),
      ∏ i, moebius (B i*(a i+((monicDerivativeRepresentative d v : F[X])+(s : F[X])^p)*(M i)))‖ ≤
        (Nat.card F : ℝ)^L *
          ((Real.sqrt (Nat.card F)+1)*(Nat.card F : ℝ)^((1-β)*(T : ℝ))) := by
  exact norm_tsum_noncoprime_moebius_product_good_fiber_of_decay (by positivity)
    (quadraticCharacterDecay_of_shortCharacterBound hbound hη hη1 hβ hscale) hp
    i₀ B a M hB hsB ha hM hcop d hd hgap v U hU hc L T hUL hLt hT hm hgood

end ChowlaAndTwinPrimeOverFqT
