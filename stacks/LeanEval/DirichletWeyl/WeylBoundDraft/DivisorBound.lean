module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeFactorLoss
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.DivisorBound

/-- A uniform exponential majorant for the linear prime-exponent factor. -/
theorem succ_le_constant_mul_pow {a : ℝ} (ha : 1 < a) (e : ℕ) :
    (e : ℝ) + 1 ≤ (1 + 1 / (a - 1)) * a ^ e := by
  have hd : 0 < a - 1 := sub_pos.mpr ha
  have hA : 1 ≤ 1 + 1 / (a - 1) := le_add_of_nonneg_right (by positivity)
  have hcancel : (1 + 1 / (a - 1)) * (a - 1) = a := by
    field_simp
    ring
  induction e with
  | zero => simpa using hA
  | succ e ih =>
    have hp : 1 ≤ a ^ e := one_le_pow₀ ha.le
    have hinc : 1 ≤ (1 + 1 / (a - 1)) * a ^ e * (a - 1) := by
      calc
        1 ≤ a * a ^ e := one_le_mul_of_one_le_of_one_le ha.le hp
        _ = ((1 + 1 / (a - 1)) * (a - 1)) * a ^ e := by rw [hcancel]
        _ = _ := by ring
    rw [Nat.cast_succ, pow_succ]
    nlinarith

/-- The factor at a prime is uniformly bounded by a small power of its prime power. -/
theorem prime_exponent_bound (δ : ℝ) (hδ : 0 < δ) (p e : ℕ) (hp : 2 ≤ p) :
    (e : ℝ) + 1 ≤ (1 + 1 / ((2 : ℝ) ^ δ - 1)) * ((p : ℝ) ^ e) ^ δ := by
  have ha : 1 < (2 : ℝ) ^ δ := Real.one_lt_rpow (by norm_num) hδ
  apply (succ_le_constant_mul_pow ha e).trans
  apply mul_le_mul_of_nonneg_left _ (by have : 0 < (2 : ℝ) ^ δ - 1 := sub_pos.mpr ha; positivity)
  have hbase : (2 : ℝ) ^ δ ≤ (p : ℝ) ^ δ :=
    Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp) hδ.le
  calc
    ((2 : ℝ) ^ δ) ^ e ≤ ((p : ℝ) ^ δ) ^ e := pow_le_pow_left₀ (by positivity) hbase e
    _ = ((p : ℝ) ^ e) ^ δ := by
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg p),
        ← Real.rpow_natCast_mul (Nat.cast_nonneg p)]
      congr 1
      ring

/-- Divisor counts grow slower than every positive power, uniformly over positive integers. -/
theorem exists_divisor_subpower (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let A : ℝ := 1 + 1 / ((2 : ℝ) ^ δ - 1)
  have hA : 1 ≤ A := by
    dsimp [A]
    have hpos : 0 < (2 : ℝ) ^ δ - 1 :=
      sub_pos.mpr (Real.one_lt_rpow (show (1 : ℝ) < 2 by norm_num) hδ)
    exact le_add_of_nonneg_right (le_of_lt (one_div_pos.mpr hpos))
  obtain ⟨C, hC, hbound⟩ := exists_primeFactor_loss A δ hA hδ
  refine ⟨C, hC, ?_⟩
  intro n hn
  have hn0 : n ≠ 0 := ne_of_gt hn
  have hp : (∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1)) ≤
      ∏ p ∈ n.primeFactors, A * ((p : ℝ) ^ n.factorization p) ^ δ := by
    apply Finset.prod_le_prod₀
    · intro p _; positivity
    · intro p hp
      exact prime_exponent_bound δ hδ p (n.factorization p)
        (Nat.prime_of_mem_primeFactors hp).two_le
  have hprod : (∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p) ^ δ) =
      (n : ℝ) ^ δ := by
    rw [Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    congr 1
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn0).symm
  calc
    (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
      rw [Nat.card_divisors hn0]
      push_cast
      rfl
    _ ≤ A ^ n.primeFactors.card * (n : ℝ) ^ δ := by
      simpa [Finset.prod_mul_distrib, hprod] using hp
    _ ≤ (C * (n : ℝ) ^ δ) * (n : ℝ) ^ δ :=
      mul_le_mul_of_nonneg_right (hbound n hn0) (by positivity)
    _ = C * (n : ℝ) ^ ε := by
      rw [mul_assoc, ← Real.rpow_add (by exact_mod_cast hn)]
      congr 2
      dsimp [δ]
      ring

/-- A real harmonic sum is absorbed by any positive power with an explicit constant. -/
theorem harmonic_sum_le_rpow (η : ℝ) (hη : 0 < η) (N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, 1 / (n : ℝ)) ≤ (1 + 1 / η) * (N : ℝ) ^ η := by
  have hsum : (∑ n ∈ Finset.Icc 1 N, 1 / (n : ℝ)) = (harmonic N : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    simp only [one_div]
  rw [hsum]
  calc
    (harmonic N : ℝ) ≤ 1 + Real.log (N : ℝ) := harmonic_le_one_add_log N
    _ ≤ (N : ℝ) ^ η + (N : ℝ) ^ η / η :=
      add_le_add (Real.one_le_rpow (by exact_mod_cast hN) hη.le)
        (Real.log_le_rpow_div (Nat.cast_nonneg N) hη)
    _ = _ := by ring

/-- The weighted square divisor sum also grows slower than every positive power. -/
theorem exists_divisor_square_weighted_sum (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      (∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ 2 / (n : ℝ)) ≤
        C * (N : ℝ) ^ ε := by
  have he4 : 0 < ε / 4 := by positivity
  have he2 : 0 < ε / 2 := by positivity
  obtain ⟨C, hC, hbound⟩ := exists_divisor_subpower (ε / 4) he4
  refine ⟨C ^ 2 * (1 + 1 / (ε / 2)), by positivity, ?_⟩
  intro N hN
  have hterm (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
      (n.divisors.card : ℝ) ^ 2 / (n : ℝ) ≤
        (C ^ 2 * (N : ℝ) ^ (ε / 2)) * (1 / (n : ℝ)) := by
    have hnpos : 0 < n := (Finset.mem_Icc.mp hn).1
    have hnN : (n : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp hn).2
    have hs : (n.divisors.card : ℝ) ^ 2 ≤ C ^ 2 * (N : ℝ) ^ (ε / 2) := by
      calc
        (n.divisors.card : ℝ) ^ 2 ≤ (C * (n : ℝ) ^ (ε / 4)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (hbound n hnpos) 2
        _ = C ^ 2 * (n : ℝ) ^ (ε / 2) := by
          rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
          congr 2
          norm_num
          ring
        _ ≤ C ^ 2 * (N : ℝ) ^ (ε / 2) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg n) hnN he2.le) (sq_nonneg C)
    simpa [div_eq_mul_inv] using div_le_div_of_nonneg_right hs (Nat.cast_nonneg n)
  calc
    (∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ 2 / (n : ℝ)) ≤
        ∑ n ∈ Finset.Icc 1 N, (C ^ 2 * (N : ℝ) ^ (ε / 2)) * (1 / (n : ℝ)) :=
      Finset.sum_le_sum hterm
    _ = (C ^ 2 * (N : ℝ) ^ (ε / 2)) * (∑ n ∈ Finset.Icc 1 N, 1 / (n : ℝ)) := by
      rw [Finset.mul_sum]
    _ ≤ (C ^ 2 * (N : ℝ) ^ (ε / 2)) * ((1 + 1 / (ε / 2)) * (N : ℝ) ^ (ε / 2)) :=
      mul_le_mul_of_nonneg_left (harmonic_sum_le_rpow (ε / 2) he2 N hN) (by positivity)
    _ = (C ^ 2 * (1 + 1 / (ε / 2))) * (N : ℝ) ^ ε := by
      calc
        _ = (C ^ 2 * (1 + 1 / (ε / 2))) *
            ((N : ℝ) ^ (ε / 2) * (N : ℝ) ^ (ε / 2)) := by ring
        _ = _ := by
          rw [← Real.rpow_add (show (0 : ℝ) < N by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN))]
          congr 2
          ring

end DirichletWeylBound.DivisorBound
