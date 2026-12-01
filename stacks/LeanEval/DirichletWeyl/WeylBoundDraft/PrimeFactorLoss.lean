module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Tactic.Positivity
import Mathlib

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound

/-- A constant for each member of a finite set of positive integers is absorbed by
an arbitrarily small power of their product. -/
theorem exists_constant_pow_card_le_product_rpow (A η : ℝ) (hA : 1 ≤ A) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : Finset ℕ, (∀ n ∈ s, 1 ≤ n) →
      A ^ s.card ≤ C * (∏ n ∈ s, (n : ℝ)) ^ η := by
  obtain ⟨N, hN⟩ := exists_nat_gt (A ^ (1 / η))
  have hA0 : 0 ≤ A := le_trans zero_le_one hA
  have hlarge (n : ℕ) (hn : N ≤ n) : A ≤ (n : ℝ) ^ η := by
    have hbase : A ^ (1 / η) ≤ (n : ℝ) := hN.le.trans (by exact_mod_cast hn)
    have hp := Real.rpow_le_rpow (Real.rpow_nonneg hA0 _) hbase hη.le
    rwa [← Real.rpow_mul hA0, one_div_mul_cancel (ne_of_gt hη), Real.rpow_one] at hp
  refine ⟨A ^ N, pow_pos (lt_of_lt_of_le zero_lt_one hA) _, ?_⟩
  intro s hs
  let S := s.filter (fun n => n < N)
  let T := s.filter (fun n => ¬ n < N)
  have hcard : S.card ≤ N := by
    have hsub : S ⊆ Finset.range N := by
      intro n hn
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
    simpa using Finset.card_le_card hsub
  have hpT : (∏ n ∈ T, A) ≤ ∏ n ∈ T, (n : ℝ) ^ η := by
    apply Finset.prod_le_prod₀
    · intro n _
      exact hA0
    · intro n hn
      exact hlarge n (Nat.le_of_not_lt (Finset.mem_filter.mp hn).2)
  have hpSub : (∏ n ∈ T, (n : ℝ) ^ η) ≤ ∏ n ∈ s, (n : ℝ) ^ η := by
    apply Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.filter_subset _ _)
    · intro n _
      exact Real.rpow_nonneg (Nat.cast_nonneg _) _
    · intro n hn _
      exact Real.one_le_rpow (by exact_mod_cast hs n hn) hη.le
  calc
    A ^ s.card = (∏ n ∈ S, A) * ∏ n ∈ T, A := by
      simpa [S,T] using (Finset.prod_filter_mul_prod_filter_not s (fun n => n < N)
        (fun _ => A)).symm
    _ ≤ A ^ S.card * ∏ n ∈ T, (n : ℝ) ^ η := by
      simpa using mul_le_mul_of_nonneg_left hpT (show 0 ≤ ∏ n ∈ S, A by positivity)
    _ ≤ A ^ N * ∏ n ∈ s, (n : ℝ) ^ η :=
      mul_le_mul (pow_le_pow_right₀ hA hcard) hpSub (by positivity) (by positivity)
    _ = _ := by rw [Real.finsetProd_rpow _ _ (fun n _ => Nat.cast_nonneg n)]

/-- The accumulated absolute constants at prime factors are subpolynomial. -/
theorem exists_primeFactor_loss (A η : ℝ) (hA : 1 ≤ A) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n ≠ 0 →
      A ^ n.primeFactors.card ≤ C * (n : ℝ) ^ η := by
  obtain ⟨C, hC, h⟩ := exists_constant_pow_card_le_product_rpow A η hA hη
  refine ⟨C, hC, ?_⟩
  intro n hn
  have hs (p : ℕ) (hp : p ∈ n.primeFactors) : 1 ≤ p :=
    (Nat.prime_of_mem_primeFactors hp).one_le
  apply (h n.primeFactors hs).trans
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply Real.rpow_le_rpow (Finset.prod_nonneg (fun p _ => Nat.cast_nonneg p)) _ hη.le
  have hb := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)
  rw [← Nat.cast_prod]
  exact_mod_cast hb

end DirichletWeylBound
