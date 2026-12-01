module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharacterMoments
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Data.Nat.Cast.Order.Field
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.CharacterLargeSieve

open CharacterMoments

variable {q : ℕ} [NeZero q]

noncomputable def unitBucket (s : Finset ℕ) (u : (ZMod q)ˣ) : Finset ℕ :=
  s.filter (fun n => (n : ZMod q) = (u : ZMod q))

noncomputable def bucketCoefficients (s : Finset ℕ) (a : ℕ → ℂ) (u : (ZMod q)ˣ) : ℂ :=
  ∑ n ∈ unitBucket s u, a n

/-- Grouping a finite character sum into unit-residue buckets; nonunits contribute zero. -/
theorem bucket_characterSum (s : Finset ℕ) (a : ℕ → ℂ) (χ : DirichletCharacter ℂ q) :
    characterSum χ (bucketCoefficients s a) = ∑ n ∈ s, a n * χ (n : ZMod q) := by
  classical
  unfold characterSum bucketCoefficients unitBucket
  simp only [Finset.sum_mul, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hunit : IsUnit (n : ZMod q)
  · obtain ⟨u, hu⟩ := hunit
    rw [← hu]
    simp only [Units.val_inj]
    simp
  · have hne : ∀ u : (ZMod q)ˣ, (n : ZMod q) ≠ (u : ZMod q) := by
      intro u he
      exact hunit (he.symm ▸ u.isUnit)
    simp [hne, χ.map_nonunit hunit]

omit [NeZero q] in
/-- Each bucket has at most one element for each possible quotient by the modulus. -/
theorem bucket_card_le (N : ℕ) (u : (ZMod q)ˣ) :
    (unitBucket (Finset.Icc 1 N) u).card ≤ N / q + 1 := by
  classical
  have hmap : Set.MapsTo (fun n : ℕ => n / q) (unitBucket (Finset.Icc 1 N) u)
      (Finset.range (N / q + 1)) := by
    intro n hn
    have hnN : n ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
    exact Finset.mem_range.mpr (by exact Nat.lt_succ_of_le (Nat.div_le_div_right (c := q) hnN))
  have hinj : Set.InjOn (fun n : ℕ => n / q) (unitBucket (Finset.Icc 1 N) u) := by
    intro n hn m hm hdiv
    have he : (n : ZMod q) = (m : ZMod q) :=
      (Finset.mem_filter.mp hn).2.trans (Finset.mem_filter.mp hm).2.symm
    have hmod := (ZMod.natCast_eq_natCast_iff' n m q).mp he
    have hn' := Nat.mod_add_div n q
    have hm' := Nat.mod_add_div m q
    change n / q = m / q at hdiv
    rw [hmod, hdiv] at hn'
    exact hn'.symm.trans hm'
  simpa using Finset.card_le_card_of_injOn (fun n : ℕ => n / q) hmap hinj

omit [NeZero q] in
theorem bucket_card_le_real (N : ℕ) (u : (ZMod q)ˣ) :
    ((unitBucket (Finset.Icc 1 N) u).card : ℝ) ≤ (N : ℝ) / q + 1 := by
  have h := bucket_card_le N u
  have hh : ((unitBucket (Finset.Icc 1 N) u).card : ℝ) ≤ (N / q : ℕ) + 1 := by exact_mod_cast h
  have hdiv : ((N / q : ℕ) : ℝ) ≤ (N : ℝ) / (q : ℝ) := Nat.cast_div_le
  linarith

/-- The scalar finite Cauchy--Schwarz inequality in the form needed by buckets. -/
theorem norm_sum_sq_le_card (s : Finset ℕ) (a : ℕ → ℂ) :
    ‖∑ n ∈ s, a n‖ ^ 2 ≤ (s.card : ℝ) * ∑ n ∈ s, ‖a n‖ ^ 2 := by
  calc
    _ ≤ (∑ n ∈ s, ‖a n‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg (fun n hn => norm_nonneg _))).mpr
        (norm_sum_le _ _)
    _ ≤ _ := sq_sum_le_card_mul_sum_sq

/-- Summing the bucket energies can only discard the nonunit residues. -/
theorem sum_bucket_energy_le (s : Finset ℕ) (a : ℕ → ℂ) :
    (∑ u : (ZMod q)ˣ, ∑ n ∈ unitBucket s u, ‖a n‖ ^ 2) ≤
      ∑ n ∈ s, ‖a n‖ ^ 2 := by
  classical
  unfold unitBucket
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro n hn
  by_cases hunit : IsUnit (n : ZMod q)
  · obtain ⟨u, hu⟩ := hunit
    rw [← hu]
    simp only [Units.val_inj]
    simp
  · have hne : ∀ u : (ZMod q)ˣ, (n : ZMod q) ≠ (u : ZMod q) := by
      intro u he
      exact hunit (he.symm ▸ u.isUnit)
    simp only [hne, ↓reduceIte, Finset.sum_const_zero]
    positivity

/-- A finite-support large sieve with an arbitrary uniform bound for the bucket cardinality. -/
theorem large_sieve_of_bucket_card (s : Finset ℕ) (a : ℕ → ℂ) {B : ℝ}
    (hB : 0 ≤ B) (hcard : ∀ u : (ZMod q)ˣ, ((unitBucket s u).card : ℝ) ≤ B) :
    (∑ χ : DirichletCharacter ℂ q, ‖∑ n ∈ s, a n * χ (n : ZMod q)‖ ^ 2) ≤
      (q.totient : ℝ) * B * ∑ n ∈ s, ‖a n‖ ^ 2 := by
  classical
  have he : (∑ χ : DirichletCharacter ℂ q, ‖∑ n ∈ s, a n * χ (n : ZMod q)‖ ^ 2) =
      (q.totient : ℝ) * ∑ u : (ZMod q)ˣ, ‖bucketCoefficients s a u‖ ^ 2 := by
    simpa only [bucket_characterSum] using character_parseval (q := q) (bucketCoefficients (q := q) s a)
  rw [he]
  calc
    _ ≤ (q.totient : ℝ) * ∑ u : (ZMod q)ˣ, B * (∑ n ∈ unitBucket s u, ‖a n‖ ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply Finset.sum_le_sum
      intro u hu
      exact (norm_sum_sq_le_card (unitBucket s u) a).trans
        (mul_le_mul_of_nonneg_right (hcard u) (Finset.sum_nonneg (fun n hn => sq_nonneg _)))
    _ = (q.totient : ℝ) * B * (∑ u : (ZMod q)ˣ, ∑ n ∈ unitBucket s u, ‖a n‖ ^ 2) := by
      rw [← Finset.mul_sum]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_bucket_energy_le s a) (by positivity)

/-- The fixed-modulus Dirichlet character large sieve, including modulus one. -/
theorem character_large_sieve (N : ℕ) (a : ℕ → ℂ) :
    (∑ χ : DirichletCharacter ℂ q, ‖∑ n ∈ Finset.Icc 1 N, a n * χ (n : ZMod q)‖ ^ 2) ≤
      ((N : ℝ) + q) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  have hq : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
  have ht : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  have h := large_sieve_of_bucket_card (Finset.Icc 1 N) a
    (by positivity : 0 ≤ (N : ℝ) / q + 1) (bucket_card_le_real N)
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg (fun n hn => sq_nonneg _)))
  calc
    (q.totient : ℝ) * ((N : ℝ) / q + 1) ≤ (q : ℝ) * ((N : ℝ) / q + 1) :=
      mul_le_mul_of_nonneg_right ht (by positivity)
    _ = (N : ℝ) + q := by field_simp

end DirichletWeylBound.CharacterLargeSieve
