module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.OverlapDivisorBound
public import LeanEval.Chowla.ChowlaDraft.PolynomialRadical
public import LeanEval.Chowla.ChowlaDraft.SquareProgression

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-! Arithmetic counting of derivative candidates with odd support confined to fixed factors. -/

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial
open scoped BigOperators Classical

variable {F : Type*} [Field F] [Finite F]

/-- Candidates whose nonzero affine numerator has all odd prime factors supported on `M*Q`. -/
def principalParityCandidates (d : ℕ) (M Q a : F[X]) : Set F[X] :=
  {g | g.degree < d ∧ a + g * M ^ 2 ≠ 0 ∧ oddRadical (a + g * M ^ 2) ∣ M * Q}

omit [Finite F] in
/-- Every candidate lies in a square-value progression indexed by a pair of monic divisors.
The scalar factor from normalized factorization is retained. -/
theorem principalParityCandidates_subset_iUnion (d : ℕ) (M Q a : F[X]) :
    principalParityCandidates d M Q a ⊆
      ⋃ A : monicDivisors M × monicDivisors Q,
        squareValueProgression d (M ^ 2) (A.1.val * A.2.val) a := by
  intro g hg
  obtain ⟨AM, AU, hAM, hAU, hdM, hdQ, _, c, _, b, _, he⟩ :=
    exists_eq_C_mul_divisors_mul_sq_of_oddRadical_dvd hg.2.1 hg.2.2
  apply Set.mem_iUnion.mpr
  refine ⟨(⟨AM, hAM, hdM⟩, ⟨AU, hAU, hdQ⟩), hg.1, c, b, ?_⟩
  simpa only [mul_assoc] using he

/-- Exact finite-union upper bound before invoking any uniform divisor estimate. -/
theorem ncard_principalParityCandidates_le_tsum (d : ℕ) {M Q : F[X]}
    (hM : M ≠ 0) (hQ : Q ≠ 0) (a : F[X]) :
    (principalParityCandidates d M Q a).ncard ≤
      ∑' A : monicDivisors M × monicDivisors Q,
        (squareValueProgression d (M ^ 2) (A.1.val * A.2.val) a).ncard := by
  let : Finite (monicDivisors M) := (finite_monicDivisors hM).to_subtype
  let : Finite (monicDivisors Q) := (finite_monicDivisors hQ).to_subtype
  let := Fintype.ofFinite (monicDivisors M × monicDivisors Q)
  have hfin (A : monicDivisors M × monicDivisors Q) :
      (squareValueProgression d (M ^ 2) (A.1.val * A.2.val) a).Finite := by
    apply (finite_degree_ball d (0 : F[X])).subset
    intro g hg
    change (g - 0).degree < d
    simpa only [sub_zero] using hg.1
  rw [tsum_fintype]
  exact (Set.ncard_le_ncard (principalParityCandidates_subset_iUnion d M Q a)
    (Set.finite_iUnion hfin)).trans (Set.ncard_iUnion_le_of_fintype _)

/-- Divisor-pair labels cost at most an arbitrarily small exponential rate. -/
theorem card_monicDivisors_pair_le_const_rpow (B γ : ℝ) (hB : 0 ≤ B) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (M Q : F[X]), M ≠ 0 → Q ≠ 0 →
      (M.natDegree : ℝ) + Q.natDegree ≤ B * d →
      (Nat.card (monicDivisors M) : ℝ) * Nat.card (monicDivisors Q) ≤
        C * (Nat.card F : ℝ) ^ (γ * (d : ℝ)) := by
  obtain ⟨C, hC, hb⟩ := prod_card_monicDivisors_le_const_rpow (F := F) (ι := Bool) B γ hB hγ
  refine ⟨C, hC, fun d M Q hM hQ hdeg => ?_⟩
  let T : Bool → F[X] := fun i => if i then M else Q
  have hT : ∀ i, T i ≠ 0 := by intro i; cases i <;> assumption
  have hd : (∑ i, ((T i).natDegree : ℝ)) ≤ B * d := by
    simpa [T, add_comm] using hdeg
  simpa [T, mul_comm] using hb d T hT hd

/-- Uniform square-root-scale bound for the principal-parity candidates.
The offset is arbitrary, and `M,Q` need not be squarefree. -/
theorem principal_parity_candidate_bound (B γ : ℝ) (hB : 0 ≤ B) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (M Q a : F[X]), M.Monic → Q ≠ 0 →
      (M.natDegree : ℝ) + Q.natDegree ≤ B * d →
      ((principalParityCandidates d M Q a).ncard : ℝ) ≤
        C * (Nat.card F : ℝ) ^ ((1 / 2 + γ) * (d : ℝ)) := by
  have hhalf : 0 < γ / 2 := half_pos hγ
  have hden : 0 < 3 * B + 1 := by linarith
  let ε : ℝ := 1 / (3 * B + 1)
  have hε : 0 < ε := one_div_pos.mpr hden
  obtain ⟨Cp, hCp, hprog⟩ := square_value_progression_bound (F := F) hhalf hε
  obtain ⟨Ct, hCt, htuple⟩ := card_monicDivisors_pair_le_const_rpow (F := F) B (γ / 2) hB hhalf
  refine ⟨Ct * Cp, mul_pos hCt hCp, fun d M Q a hM hQ hdeg => ?_⟩
  let : Finite (monicDivisors M) := (finite_monicDivisors hM.ne_zero).to_subtype
  let : Finite (monicDivisors Q) := (finite_monicDivisors hQ).to_subtype
  let := Fintype.ofFinite (monicDivisors M)
  let := Fintype.ofFinite (monicDivisors Q)
  have hq0 : 0 < (Nat.card F : ℝ) := by exact_mod_cast (Nat.card_pos (α := F))
  have hbound (A : monicDivisors M × monicDivisors Q) :
      ((squareValueProgression d (M ^ 2) (A.1.val * A.2.val) a).ncard : ℝ) ≤
        Cp * (Nat.card F : ℝ) ^ ((1 / 2 + γ / 2) * (d : ℝ)) := by
    apply hprog d (M ^ 2) (A.1.val * A.2.val) a (hM.pow 2) (A.1.prop.1.mul A.2.prop.1)
    have hAM : A.1.val.natDegree ≤ M.natDegree := natDegree_le_of_dvd A.1.prop.2 hM.ne_zero
    have hAU : A.2.val.natDegree ≤ Q.natDegree := natDegree_le_of_dvd A.2.prop.2 hQ
    have hsum : ((M ^ 2).natDegree : ℝ) + (A.1.val * A.2.val).natDegree ≤
        (3 * B + 1) * d := by
      rw [natDegree_pow, natDegree_mul A.1.prop.1.ne_zero A.2.prop.1.ne_zero]
      push_cast
      have hAM' : (A.1.val.natDegree : ℝ) ≤ M.natDegree := by exact_mod_cast hAM
      have hAU' : (A.2.val.natDegree : ℝ) ≤ Q.natDegree := by exact_mod_cast hAU
      have hQ0 : (0 : ℝ) ≤ Q.natDegree := Nat.cast_nonneg _
      have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
      nlinarith
    calc
      _ ≤ ε * ((3 * B + 1) * d) := mul_le_mul_of_nonneg_left hsum hε.le
      _ = d := by
        dsimp [ε]
        rw [one_div, ← mul_assoc, inv_mul_cancel₀ hden.ne', one_mul]
  have hnat := ncard_principalParityCandidates_le_tsum d hM.ne_zero hQ a
  rw [tsum_fintype] at hnat
  have hreal : ((principalParityCandidates d M Q a).ncard : ℝ) ≤
      ∑ A : monicDivisors M × monicDivisors Q,
        ((squareValueProgression d (M ^ 2) (A.1.val * A.2.val) a).ncard : ℝ) := by
    exact_mod_cast hnat
  calc
    _ ≤ ∑ A : monicDivisors M × monicDivisors Q,
        ((squareValueProgression d (M ^ 2) (A.1.val * A.2.val) a).ncard : ℝ) := hreal
    _ ≤ ∑ _A : monicDivisors M × monicDivisors Q,
        Cp * (Nat.card F : ℝ) ^ ((1 / 2 + γ / 2) * (d : ℝ)) :=
      Finset.sum_le_sum fun A _ => hbound A
    _ = ((Nat.card (monicDivisors M) : ℝ) * Nat.card (monicDivisors Q)) *
        (Cp * (Nat.card F : ℝ) ^ ((1 / 2 + γ / 2) * (d : ℝ))) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Fintype.card_prod, Nat.card_eq_fintype_card, Nat.cast_mul]
    _ ≤ (Ct * (Nat.card F : ℝ) ^ ((γ / 2) * (d : ℝ))) *
        (Cp * (Nat.card F : ℝ) ^ ((1 / 2 + γ / 2) * (d : ℝ))) :=
      mul_le_mul_of_nonneg_right (htuple d M Q hM.ne_zero hQ hdeg)
        (mul_nonneg hCp.le (Real.rpow_nonneg hq0.le _))
    _ = (Ct * Cp) * (Nat.card F : ℝ) ^ ((1 / 2 + γ) * (d : ℝ)) := by
      rw [mul_mul_mul_comm, ← Real.rpow_add hq0]
      congr 2
      ring

end ChowlaAndTwinPrimeOverFqT
