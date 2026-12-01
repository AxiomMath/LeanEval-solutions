module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.CompleteCharacterSums
public import LeanEval.Chowla.ChowlaDraft.DivisorFactorization
public import LeanEval.Chowla.ChowlaDraft.QuadraticImprimitiveInclusion
public import LeanEval.Chowla.ChowlaDraft.ShortDivisorResidueBall

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Adapter from primitive to imprimitive quadratic bounds

Defines `PrimitiveQuadraticShortBound` and deduces the corresponding bound for arbitrary nontrivial quadratic characters modulo a squarefree monic polynomial (`quadratic_imprimitive_bound_of_primitive`).
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT
noncomputable section
open Polynomial UniqueFactorizationMonoid
open scoped BigOperators Classical
variable {F : Type*} [Field F] [Fintype F]

/-- The literal primitive estimate is a hypothesis, restricted to actual primitive characters. -/
def PrimitiveQuadraticShortBound (F : Type*) [Field F] [Fintype F] (A : ℝ) : Prop :=
  ∀ (C : F[X]) (hC : C.Monic) (hsC : Squarefree C)
    (χ : MulChar (F[X] ⧸ Ideal.span {C}) ℤ), χ.IsQuadratic → χ ≠ 1 →
    SquarefreeQuotientPrimitive hC hsC χ → ∀ (a : F[X]) (u : ℕ), u ≤ C.natDegree →
      ‖quadraticShortCharacterSum F C χ a u‖ ≤
        A*((C.natDegree-1).choose u : ℝ)*(Nat.card F : ℝ)^((u : ℝ)/2)

/-- Quadratic values have norm at most one, including nonunit values. -/
theorem norm_quadratic_mulChar_apply_le_one {R : Type*} [CommMonoid R]
    {χ : MulChar R ℤ} (hχ : χ.IsQuadratic) (x : R) : ‖χ x‖ ≤ 1 := by
  rcases hχ x with h | h | h <;> rw [h] <;> norm_num

/-- Adding forced elements embeds subset choices into a larger binomial coefficient. -/
theorem choose_le_choose_shift (n u k : ℕ) : n.choose u ≤ (n+k).choose (u+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, Nat.add_succ, Nat.choose_succ_succ]
    omega

omit [Fintype F] in
/-- A squarefree modulus has one monic divisor per subset of its prime support. -/
theorem card_monicDivisors_squarefree {D : F[X]} (hD : D.Monic) (hs : Squarefree D) :
    Nat.card (monicDivisors D) = 2 ^ (normalizedFactors D).toFinset.card := by
  rw [card_monicDivisors_eq_prod hD.ne_zero]
  have hn := (squarefree_iff_nodup_normalizedFactors hD.ne_zero).mp hs
  calc
    _ = ∏ _P ∈ (normalizedFactors D).toFinset, (2 : ℕ) := by
      apply Finset.prod_congr rfl
      intro P hP
      rw [Multiset.count_eq_one_of_mem hn (Multiset.mem_toFinset.mp hP)]
    _ = _ := by simp

/-- A single divisor contribution obeys the ambient binomial bound, retaining the long-divisor branch. -/
theorem norm_shortDivisor_le_ambient {A : ℝ} (hA : 1 ≤ A)
    (hbound : PrimitiveQuadraticShortBound F A)
    {C d : F[X]} (hC : C.Monic) (hsC : Squarefree C) (hd : d.Monic)
    (χ : MulChar (F[X] ⧸ Ideal.span {C}) ℤ) (hχ : χ.IsQuadratic) (hnχ : χ ≠ 1)
    (hpχ : SquarefreeQuotientPrimitive hC hsC χ) (hCpos : 0 < C.natDegree)
    (a : F[X]) {t m : ℕ} (ht : t < m) (hdim : C.natDegree+d.natDegree ≤ m) :
    ‖∑' s : {s : degreeLT F t // d ∣ a+s.val},
      χ (Ideal.Quotient.mk (Ideal.span {C}) (a+s.val.val))‖ ≤
      A*((m-1).choose t : ℝ)*(Nat.card F : ℝ)^((t : ℝ)/2) := by
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hq : (1 : ℝ) ≤ Nat.card F := by exact_mod_cast Nat.card_pos (α := F)
  have hB0 : 0 ≤ A*((m-1).choose t : ℝ)*(Nat.card F : ℝ)^((t : ℝ)/2) := by positivity
  by_cases hdsmall : d.natDegree ≤ t
  · rw [tsum_shortDivisor_character_eq hd a hdsmall, norm_mul]
    have hcoeff := norm_quadratic_mulChar_apply_le_one hχ (Ideal.Quotient.mk (Ideal.span {C}) d)
    apply (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)).trans
    rw [one_mul]
    by_cases hu : t-d.natDegree ≤ C.natDegree
    · apply (hbound C hC hsC χ hχ hnχ hpχ (shortDivisorOffset a d) _ hu).trans
      have hchoose : (C.natDegree-1).choose (t-d.natDegree) ≤ (m-1).choose t := by
        have hshift := choose_le_choose_shift (C.natDegree-1) (t-d.natDegree) d.natDegree
        rw [Nat.sub_add_cancel hdsmall] at hshift
        exact hshift.trans (Nat.choose_le_choose t (by omega))
      have hpow : (Nat.card F : ℝ)^(((t-d.natDegree : ℕ) : ℝ)/2) ≤
          (Nat.card F : ℝ)^((t : ℝ)/2) :=
        Real.rpow_le_rpow_of_exponent_le hq
          (div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le t d.natDegree) (by norm_num))
      exact mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast hchoose) hA0)
        hpow (by positivity) (by positivity)
    · rw [quadraticShortCharacterSum_eq_zero_of_natDegree_le C hC χ hnχ _ _ (by omega), norm_zero]
      exact hB0
  · rw [tsum_shortDivisor_of_degree_lt a hd (t := t) (by omega)
      (fun f => χ (Ideal.Quotient.mk (Ideal.span {C}) (a+f)))]
    have hterm : ∀ f, ‖χ (Ideal.Quotient.mk (Ideal.span {C}) (a+f))‖ ≤ 1 :=
      fun f => norm_quadratic_mulChar_apply_le_one hχ _
    have hB1 : 1 ≤ A*((m-1).choose t : ℝ)*(Nat.card F : ℝ)^((t : ℝ)/2) := by
      have hc : (1 : ℝ) ≤ ((m-1).choose t : ℝ) := by
        exact_mod_cast Nat.choose_pos (show t ≤ m-1 by omega)
      have hp : (1 : ℝ) ≤ (Nat.card F : ℝ)^((t : ℝ)/2) := Real.one_le_rpow hq (by positivity)
      have hac : 1 ≤ A*((m-1).choose t : ℝ) := by simpa only [one_mul] using (mul_le_mul hA hc (by norm_num) hA0)
      simpa only [one_mul] using (mul_le_mul hac hp (by norm_num) (by positivity))
    split_ifs
    · exact (hterm _).trans hB1
    · simpa only [norm_zero] using hB0

/-- A nontrivial quotient Jacobi character forces the modulus to have positive degree. -/
private theorem natDegree_pos_of_jacobi_ne_one {C : F[X]} (hC : C.Monic)
    (hn : quotientJacobi hC ≠ 1) : 0 < C.natDegree := by
  by_contra h
  have he : C=1 := hC.natDegree_eq_zero.mp (by omega)
  subst C
  exact hn quotientJacobi_one

/-- Conditional imprimitive bound with the explicit number of inactive-prime subsets.
This does not assert the sharper original short-character estimate. -/
theorem quadratic_imprimitive_bound_of_primitive {A : ℝ} (hA : 1 ≤ A)
    (hbound : PrimitiveQuadraticShortBound F A) (hF : ringChar F ≠ 2)
    {E : F[X]} (hE : E.Monic) (hs : Squarefree E)
    (χ : MulChar (F[X] ⧸ Ideal.span {E}) ℤ) (hχ : χ.IsQuadratic) (hnχ : χ ≠ 1)
    (a : F[X]) (t : ℕ) (ht : t ≤ E.natDegree) :
    ‖quadraticShortCharacterSum F E χ a t‖ ≤
      (2 : ℝ) ^ (normalizedFactors (quadraticInactiveModulus hE hs χ)).toFinset.card *
        A*((E.natDegree-1).choose t : ℝ)*(Nat.card F : ℝ)^((t : ℝ)/2) := by
  by_cases hteq : t = E.natDegree
  · subst t
    rw [quadraticShortCharacterSum_natDegree_eq_zero E hE χ hnχ a, norm_zero]
    positivity
  have htlt : t < E.natDegree := lt_of_le_of_ne ht hteq
  let C := quadraticActiveConductor hE hs χ
  let D := quadraticInactiveModulus hE hs χ
  have hC : C.Monic := quadraticActiveConductor_monic hE hs χ
  have hD : D.Monic := quadraticInactiveModulus_monic hE hs χ
  have hsplit : Squarefree C ∧ Squarefree D ∧ IsCoprime C D :=
    quadratic_conductor_squarefree_coprime hE hs χ
  have hnC : quotientJacobi hC ≠ 1 := quadratic_conductor_nonprincipal hF hE hs hχ hnχ
  have hpC : SquarefreeQuotientPrimitive hC hsplit.1 (quotientJacobi hC) :=
    quadratic_conductor_primitive hF hE hs χ
  have hcpos : 0 < C.natDegree := natDegree_pos_of_jacobi_ne_one hC hnC
  have hdeg : C.natDegree+D.natDegree = E.natDegree := by
    rw [← natDegree_mul hC.ne_zero hD.ne_zero]
    exact congrArg natDegree (quadratic_conductor_mul_inactive hE hs χ)
  let := (finite_monicDivisors hD.ne_zero).fintype
  rw [quadraticShortCharacterSum_conductor_inclusion hF hE hs χ hχ a t, tsum_fintype]
  let B : ℝ := A*((E.natDegree-1).choose t : ℝ)*(Nat.card F : ℝ)^((t : ℝ)/2)
  have hb (d : monicDivisors D) :
      ‖moebius d.val * ∑' s : {s : degreeLT F t // d.val ∣ a+s.val},
        quotientJacobi hC (Ideal.Quotient.mk _ (a+s.val.val))‖ ≤ B := by
    have hds : Squarefree d.val := hsplit.2.1.squarefree_of_dvd d.prop.2
    have hmu : ‖moebius d.val‖ = (1 : ℝ) := by rw [hds.moebius_eq]; simp
    rw [norm_mul, hmu, one_mul]
    exact norm_shortDivisor_le_ambient hA hbound hC hsplit.1 d.prop.1
      (quotientJacobi hC) (quotientJacobi_isQuadratic hC) hnC hpC hcpos a htlt
      (by have hdle := natDegree_le_of_dvd d.prop.2 hD.ne_zero; omega)
  calc
    _ ≤ ∑ _d : monicDivisors D, B :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun d _ => hb d))
    _ = (2 : ℝ)^(normalizedFactors D).toFinset.card * B := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Nat.card_eq_fintype_card, card_monicDivisors_squarefree hD hsplit.2.1, Nat.cast_pow, Nat.cast_ofNat]
    _ = _ := by dsimp [B, D]; ring
end
end ChowlaAndTwinPrimeOverFqT
