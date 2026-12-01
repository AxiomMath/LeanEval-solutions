module

public import LeanEval.DirichletWeyl.WeylBoundDraft.LocalZDefinitions
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompleteCharacterSumPrimitive
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompleteCharacterSumIntermediate
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.LocalZNonprincipal

open Complex LocalZ CompleteCharacterSumFourier CompleteCharacterSumPrimitive
  CompleteCharacterSumIntermediate

variable {p : ℕ} [Fact p.Prime]

/-- A p-power residue is a unit modulo p^k, k>0, exactly when its exponent is zero. -/
theorem primePower_unit_pow_iff (k : ℕ) (hk : 0 < k) (n : ℕ) :
    IsUnit ((p : ZMod (p ^ k)) ^ n) ↔ n = 0 := by
  by_cases hn : n = 0
  · simp [hn]
  rw [← Nat.cast_pow, ZMod.isUnit_iff_coprime]
  simp only [Nat.coprime_pow_left_iff (Nat.pos_of_ne_zero hn),
    Nat.coprime_pow_right_iff hk, Nat.coprime_self, (Fact.out : p.Prime).ne_one, hn]

/-- Primitive local coefficients vanish away from the single zero exponent tuple. -/
theorem primitive_coefficient_support (k : ℕ) (hk : 0 < k)
    (ψ χ : DirichletCharacter ℂ (p ^ k)) (hψ : ψ.IsPrimitive) (hχ : χ.IsPrimitive)
    (n : Index) (hn : Hhat ψ χ ((p : ZMod (p ^ k)) ^ n.1.1)
      ((p : ZMod (p ^ k)) ^ n.1.2) ((p : ZMod (p ^ k)) ^ n.2.1) (p ^ n.2.2) ≠ 0) :
    n = ((0, 0), (0, 0)) := by
  have h := Hhat_support ψ χ hψ hχ _ _ _ _ hn
  simp only [Nat.cast_pow, IsUnit.mul_iff, primePower_unit_pow_iff k hk] at h
  rcases n with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  simp only [Prod.mk.injEq]
  exact ⟨⟨h.1.1.1, h.1.1.2⟩, ⟨h.1.2, h.2⟩⟩

theorem primitive_term_zero (k : ℕ) (hk : 0 < k)
    (ψ χ : DirichletCharacter ℂ (p ^ k)) (hψ : ψ.IsPrimitive) (hχ : χ.IsPrimitive)
    (η : Fin 4 → ℕ → ℂ) (s : Fin 4 → ℂ) (n : Index) (hn : n ≠ ((0, 0), (0, 0))) :
    term k ψ χ η s n = 0 := by
  unfold term
  split_ifs with ha
  · have hc : Hhat ψ χ ((p : ZMod (p ^ k)) ^ n.1.1)
        ((p : ZMod (p ^ k)) ^ n.1.2) ((p : ZMod (p ^ k)) ^ n.2.1) (p ^ n.2.2) = 0 := by
      by_contra hc
      exact hn (primitive_coefficient_support k hk ψ χ hψ hχ n hc)
    rw [hc, zero_mul]
  · rfl

theorem primitive_finite_support (k : ℕ) (hk : 0 < k)
    (ψ χ : DirichletCharacter ℂ (p ^ k)) (hψ : ψ.IsPrimitive) (hχ : χ.IsPrimitive)
    (η : Fin 4 → ℕ → ℂ) (s : Fin 4 → ℂ) :
    (Function.support (term k ψ χ η s)).Finite := by
  apply (Set.finite_singleton ((0, 0), (0, 0))).subset
  intro n hn
  by_contra he
  exact hn (primitive_term_zero k hk ψ χ hψ hχ η s n (by simpa using he))

theorem primitive_summable (k : ℕ) (hk : 0 < k)
    (ψ χ : DirichletCharacter ℂ (p ^ k)) (hψ : ψ.IsPrimitive) (hχ : χ.IsPrimitive)
    (η : Fin 4 → ℕ → ℂ) (s : Fin 4 → ℂ) : Summable (term k ψ χ η s) := by
  apply summable_of_ne_finset_zero (s := {((0, 0), (0, 0))})
  intro n hn
  exact primitive_term_zero k hk ψ χ hψ hχ η s n (by simpa using hn)

/-- The actual primitive Section7 local series consists of its constant coefficient alone. -/
theorem primitive_series (k : ℕ) (hk : 0 < k)
    (ψ χ : DirichletCharacter ℂ (p ^ k)) (hψ : ψ.IsPrimitive) (hχ : χ.IsPrimitive)
    (η : Fin 4 → ℕ → ℂ) (hη : ∀ i, η i 0 = 1) (s : Fin 4 → ℂ) :
    series k ψ χ η s = Hhat ψ χ 1 1 1 1 := by
  unfold series
  rw [tsum_eq_single ((0, 0), (0, 0)) (fun n hn => primitive_term_zero k hk ψ χ hψ hχ η s n hn)]
  simp [term, Allowed, weight, factor, hη]

/-- The actual primitive local series is jointly entire in its four complex variables. -/
theorem primitive_series_differentiable (k : ℕ) (hk : 0 < k)
    (ψ χ : DirichletCharacter ℂ (p ^ k)) (hψ : ψ.IsPrimitive) (hχ : χ.IsPrimitive)
    (η : Fin 4 → ℕ → ℂ) (hη : ∀ i, η i 0 = 1) :
    Differentiable ℂ (fun s : Fin 4 → ℂ => series k ψ χ η s) := by
  simp_rw [primitive_series k hk ψ χ hψ hχ η hη]
  exact differentiable_const _

theorem norm_primitive_series (k : ℕ) (hk : 0 < k)
    (ψ χ : DirichletCharacter ℂ (p ^ k)) (hψ : ψ.IsPrimitive) (hχ : χ.IsPrimitive)
    (η : Fin 4 → ℕ → ℂ) (hη : ∀ i, η i 0 = 1) (s : Fin 4 → ℂ) :
    ‖series k ψ χ η s‖ = Real.sqrt (p ^ k) * ‖localCharacterSum χ ψ‖ := by
  rw [primitive_series k hk ψ χ hψ hχ η hη, norm_Hhat_one ψ χ hψ, Nat.cast_pow]

theorem norm_primitive_primeSquare_series (ψ χ : DirichletCharacter ℂ (p ^ 2))
    (hψ : ψ.IsPrimitive) (hχ : χ.IsPrimitive)
    (η : Fin 4 → ℕ → ℂ) (hη : ∀ i, η i 0 = 1) (s : Fin 4 → ℂ) :
    ‖series 2 ψ χ η s‖ ≤ 2 * (p : ℝ) ^ 3 := by
  rw [primitive_series 2 (by decide) ψ χ hψ hχ η hη]
  exact norm_Hhat_primeSquare_le ψ χ hψ hχ 1 1 1 1

theorem primitive_series_zero_of_even (k : ℕ) (hk : 0 < k) (hp : 2 ∣ p)
    (ψ χ : DirichletCharacter ℂ (p ^ k)) (hψ : ψ.IsPrimitive) (hχ : χ.IsPrimitive)
    (η : Fin 4 → ℕ → ℂ) (hη : ∀ i, η i 0 = 1) (s : Fin 4 → ℂ) :
    series k ψ χ η s = 0 := by
  rw [primitive_series k hk ψ χ hψ hχ η hη]
  exact Hhat_zero_of_even (hp.trans (dvd_pow_self p (Nat.ne_of_gt hk))) ψ χ hψ hχ 1 1 1 1

/-- Exact valuation one of a pure p-power means its exponent is one. -/
theorem exponent_eq_one_of_exact_divisibility (n : ℕ) (h : p ∣ p ^ n ∧ ¬ p ^ 2 ∣ p ^ n) : n = 1 := by
  have hn : n ≠ 0 := by
    intro he
    rw [he, pow_zero, Nat.dvd_one] at h
    exact (Fact.out : p.Prime).ne_one h.1
  have hlt : n < 2 := by
    by_contra he
    exact h.2 (pow_dvd_pow p (Nat.le_of_not_gt he))
  omega

omit [Fact p.Prime] in
theorem prime_dvd_frequency_product (a b c : ℕ) (h : ¬ (a = 0 ∧ b = 0 ∧ c = 0)) :
    p ∣ p ^ a * p ^ b * p ^ c := by
  rw [← pow_add, ← pow_add]
  apply dvd_pow_self
  omega

/-- The intermediate-conductor actual coefficients have exactly two possible exponent tuples. -/
theorem intermediate_coefficient_support (ψ : DirichletCharacter ℂ p) (hψ : ψ.IsPrimitive)
    (χ : DirichletCharacter ℂ (p ^ 2)) (hχ : χ.IsPrimitive) (n : Index)
    (hn : Hhat (inducedAux ψ) χ ((p : ZMod (p ^ 2)) ^ n.1.1)
      ((p : ZMod (p ^ 2)) ^ n.1.2) ((p : ZMod (p ^ 2)) ^ n.2.1) (p ^ n.2.2) ≠ 0) :
    n = ((0, 0), (0, 1)) ∨ n = ((1, 1), (1, 0)) := by
  rcases n with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  simp only at hn
  by_cases hd : d = 0
  · subst d
    simp only [pow_zero] at hn
    have habc : ¬ (a = 0 ∧ b = 0 ∧ c = 0) := by
      rintro ⟨rfl, rfl, rfl⟩
      simp only [pow_zero] at hn
      exact hn (Hhat_all_one_eq_zero ψ hψ χ hχ)
    have hf := Hhat_nat_frequency_support ψ hψ χ hχ (p ^ a) (p ^ b) (p ^ c)
      (prime_dvd_frequency_product a b c habc) (by simpa only [Nat.cast_pow] using hn)
    exact Or.inr (by rw [exponent_eq_one_of_exact_divisibility a hf.1,
      exponent_eq_one_of_exact_divisibility b hf.2.1, exponent_eq_one_of_exact_divisibility c hf.2.2])
  · have hp : p ∣ p ^ d := dvd_pow_self p hd
    have habc : a = 0 ∧ b = 0 ∧ c = 0 := by
      by_contra he
      apply hn
      have hzero := Hhat_nat_common_divisibility_zero ψ χ hχ (p ^ a) (p ^ b) (p ^ c) (p ^ d)
        hp (prime_dvd_frequency_product a b c he)
      simpa only [Nat.cast_pow] using hzero
    rcases habc with ⟨rfl, rfl, rfl⟩
    simp only [pow_zero] at hn
    have hd1 := exponent_eq_one_of_exact_divisibility d (Hhat_r_support ψ hψ χ (p ^ d) hp hn)
    exact Or.inl (by rw [hd1])

theorem intermediate_term_zero (ψ : DirichletCharacter ℂ p) (hψ : ψ.IsPrimitive)
    (χ : DirichletCharacter ℂ (p ^ 2)) (hχ : χ.IsPrimitive)
    (η : Fin 4 → ℕ → ℂ) (s : Fin 4 → ℂ) (n : Index)
    (hn : n ≠ ((0, 0), (0, 1)) ∧ n ≠ ((1, 1), (1, 0))) :
    term 2 (inducedAux ψ) χ η s n = 0 := by
  unfold term
  split_ifs with ha
  · have hc : Hhat (inducedAux ψ) χ ((p : ZMod (p ^ 2)) ^ n.1.1)
        ((p : ZMod (p ^ 2)) ^ n.1.2) ((p : ZMod (p ^ 2)) ^ n.2.1) (p ^ n.2.2) = 0 := by
      by_contra hc
      rcases intermediate_coefficient_support ψ hψ χ hχ n hc with h | h
      · exact hn.1 h
      · exact hn.2 h
    rw [hc, zero_mul]
  · rfl

theorem intermediate_finite_support (ψ : DirichletCharacter ℂ p) (hψ : ψ.IsPrimitive)
    (χ : DirichletCharacter ℂ (p ^ 2)) (hχ : χ.IsPrimitive)
    (η : Fin 4 → ℕ → ℂ) (s : Fin 4 → ℂ) :
    (Function.support (term 2 (inducedAux ψ) χ η s)).Finite := by
  apply (Set.toFinite ({((0, 0), (0, 1)), ((1, 1), (1, 0))} : Set Index)).subset
  intro n hn
  by_contra he
  exact hn (intermediate_term_zero ψ hψ χ hχ η s n (by simpa only [Set.mem_insert_iff,
    Set.mem_singleton_iff, not_or] using he))

theorem intermediate_summable (ψ : DirichletCharacter ℂ p) (hψ : ψ.IsPrimitive)
    (χ : DirichletCharacter ℂ (p ^ 2)) (hχ : χ.IsPrimitive)
    (η : Fin 4 → ℕ → ℂ) (s : Fin 4 → ℂ) : Summable (term 2 (inducedAux ψ) χ η s) := by
  apply summable_of_ne_finset_zero (s := {((0, 0), (0, 1)), ((1, 1), (1, 0))})
  intro n hn
  exact intermediate_term_zero ψ hψ χ hχ η s n (by simpa only [Finset.mem_insert,
    Finset.mem_singleton, not_or] using hn)

/-- Finite evaluation of the actual intermediate local series, before simplifying the Dirichlet factors. -/
theorem intermediate_series_terms (ψ : DirichletCharacter ℂ p) (hψ : ψ.IsPrimitive)
    (χ : DirichletCharacter ℂ (p ^ 2)) (hχ : χ.IsPrimitive)
    (η : Fin 4 → ℕ → ℂ) (s : Fin 4 → ℂ) :
    series 2 (inducedAux ψ) χ η s = term 2 (inducedAux ψ) χ η s ((0, 0), (0, 1)) +
      term 2 (inducedAux ψ) χ η s ((1, 1), (1, 0)) := by
  unfold series
  rw [tsum_eq_sum (s := {((0, 0), (0, 1)), ((1, 1), (1, 0))})]
  · simp
  · intro n hn
    exact intermediate_term_zero ψ hψ χ hχ η s n (by simpa only [Finset.mem_insert,
      Finset.mem_singleton, not_or] using hn)

/-- The genuine Section7 intermediate local series is the sum of its two surviving weighted coefficients. -/
theorem intermediate_series (ψ : DirichletCharacter ℂ p) (hψ : ψ.IsPrimitive)
    (χ : DirichletCharacter ℂ (p ^ 2)) (hχ : χ.IsPrimitive)
    (η : Fin 4 → ℕ → ℂ) (hη : ∀ i, η i 0 = 1) (s : Fin 4 → ℂ) :
    series 2 (inducedAux ψ) χ η s =
      Hhat (inducedAux ψ) χ 1 1 1 p * factor p (η 3) (s 3) 1 +
      Hhat (inducedAux ψ) χ p p p 1 *
        (factor p (η 0) (s 0) 1 * factor p (η 1) (s 1) 1 * factor p (η 2) (s 2) 1) := by
  rw [intermediate_series_terms ψ hψ χ hχ]
  have hf (i : Fin 4) : factor p (η i) (s i) 0 = 1 := by simp [factor, hη]
  simp only [term, Allowed, pow_zero, pow_one, true_or, or_true,
    ite_true, weight, hf, one_mul, mul_one]

/-- Each prime-power Dirichlet factor is jointly entire in any selected complex coordinate. -/
theorem factor_differentiable (η : ℕ → ℂ) (n : ℕ) (i : Fin 4) :
    Differentiable ℂ (fun s : Fin 4 → ℂ => factor p η (s i) n) := by
  unfold factor
  apply Differentiable.const_mul
  apply Differentiable.const_cpow
  · exact (differentiable_apply i).const_mul _
  · exact Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne p))

theorem weight_differentiable (η : Fin 4 → ℕ → ℂ) (n : Index) :
    Differentiable ℂ (fun s : Fin 4 → ℂ => weight p η s n) := by
  exact (((factor_differentiable (η 0) n.1.1 0).mul (factor_differentiable (η 1) n.1.2 1)).mul
    (factor_differentiable (η 2) n.2.1 2)).mul (factor_differentiable (η 3) n.2.2 3)

theorem term_differentiable (k : ℕ) (ψ χ : DirichletCharacter ℂ (p ^ k))
    (η : Fin 4 → ℕ → ℂ) (n : Index) :
    Differentiable ℂ (fun s : Fin 4 → ℂ => term k ψ χ η s n) := by
  unfold term
  split_ifs with ha
  · exact (weight_differentiable η n).const_mul _
  · exact differentiable_const _

/-- Finite support makes the actual intermediate local series jointly entire, with arbitrary phases. -/
theorem intermediate_series_differentiable (ψ : DirichletCharacter ℂ p) (hψ : ψ.IsPrimitive)
    (χ : DirichletCharacter ℂ (p ^ 2)) (hχ : χ.IsPrimitive) (η : Fin 4 → ℕ → ℂ) :
    Differentiable ℂ (fun s : Fin 4 → ℂ => series 2 (inducedAux ψ) χ η s) := by
  simp_rw [intermediate_series_terms ψ hψ χ hχ]
  exact (term_differentiable 2 (inducedAux ψ) χ η _).add (term_differentiable 2 (inducedAux ψ) χ η _)

/-- A bounded phase and a right-half-plane coordinate give the expected one-prime weight. -/
theorem norm_factor_one_le (η : ℕ → ℂ) (hη : ‖η 1‖ ≤ 1) (s : ℂ) (σ : ℝ) (hs : σ ≤ s.re) :
    ‖factor p η s 1‖ ≤ (p : ℝ) ^ (-σ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  simp only [factor, Nat.cast_one, neg_one_mul, norm_mul,
    Complex.norm_natCast_cpow_of_pos (Fact.out : p.Prime).pos, neg_re]
  calc
    _ ≤ 1 * (p : ℝ) ^ (-s.re) := mul_le_mul_of_nonneg_right hη (Real.rpow_nonneg hp0.le _)
    _ ≤ _ := by
      rw [one_mul]
      exact Real.rpow_le_rpow_of_exponent_le hp1 (neg_le_neg hs)

/-- The two intermediate coefficient exponents absorb the Dirichlet decay at σ≥1/2. -/
theorem intermediate_decay_bounds (σ : ℝ) (hσ : 1 / 2 ≤ σ) :
    (p : ℝ) ^ (7 / 2 : ℝ) * (p : ℝ) ^ (-σ) ≤ (p : ℝ) ^ 3 ∧
    (p : ℝ) ^ (9 / 2 : ℝ) * ((p : ℝ) ^ (-σ) * (p : ℝ) ^ (-σ) * (p : ℝ) ^ (-σ)) ≤ (p : ℝ) ^ 3 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  constructor
  · rw [← Real.rpow_add hp0, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hp1
    norm_num
    linarith
  · rw [← Real.rpow_add hp0, ← Real.rpow_add hp0, ← Real.rpow_add hp0, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hp1
    norm_num
    linarith

/-- Uniform actual intermediate local-series estimate, including the boundary σ=1/2. -/
theorem norm_intermediate_series_le (ψ : DirichletCharacter ℂ p) (hψ : ψ.IsPrimitive)
    (χ : DirichletCharacter ℂ (p ^ 2)) (hχ : χ.IsPrimitive)
    (η : Fin 4 → ℕ → ℂ) (hη0 : ∀ i, η i 0 = 1) (hη : ∀ i, ‖η i 1‖ ≤ 1)
    (s : Fin 4 → ℂ) (σ : ℝ) (hσ : 1 / 2 ≤ σ) (hs : ∀ i, σ ≤ (s i).re) :
    ‖series 2 (inducedAux ψ) χ η s‖ ≤ 2 * (p : ℝ) ^ 3 := by
  rw [intermediate_series ψ hψ χ hχ η hη0]
  have hf (i : Fin 4) : ‖factor p (η i) (s i) 1‖ ≤ (p : ℝ) ^ (-σ) :=
    norm_factor_one_le (η i) (hη i) (s i) σ (hs i)
  have hr : ‖Hhat (inducedAux ψ) χ 1 1 1 p * factor p (η 3) (s 3) 1‖ ≤ (p : ℝ) ^ 3 := by
    rw [norm_mul]
    apply le_trans (mul_le_mul (norm_Hhat_r_dvd_le ψ hψ χ hχ p (dvd_refl p)) (hf 3) (norm_nonneg _) (by positivity))
    exact (intermediate_decay_bounds σ hσ).1
  have hm : ‖Hhat (inducedAux ψ) χ p p p 1 *
      (factor p (η 0) (s 0) 1 * factor p (η 1) (s 1) 1 * factor p (η 2) (s 2) 1)‖ ≤ (p : ℝ) ^ 3 := by
    simp only [norm_mul]
    have hc := norm_Hhat_nat_frequencies_le ψ hψ χ hχ p p p (by exact dvd_mul_of_dvd_left (dvd_mul_right p p) p)
    calc
      _ ≤ (p : ℝ) ^ (9 / 2 : ℝ) * ((p : ℝ) ^ (-σ) * (p : ℝ) ^ (-σ) * (p : ℝ) ^ (-σ)) := by
        gcongr
        · exact hf 0
        · exact hf 1
        · exact hf 2
      _ ≤ _ := (intermediate_decay_bounds σ hσ).2
  exact (norm_add_le _ _).trans (by linarith)

end DirichletWeylBound.LocalZNonprincipal
