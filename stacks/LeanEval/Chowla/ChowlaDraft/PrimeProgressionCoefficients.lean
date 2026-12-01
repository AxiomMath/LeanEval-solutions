import Mathlib
import LeanEval.Chowla.ChowlaDraft.DivisorBound
import LeanEval.Chowla.ChowlaDraft.RegularizedEulerIdentity
import LeanEval.Chowla.ChowlaDraft.WeightedCoefficientDecay

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Coefficients for prime progression sums

Defines the coprime Möbius norm weight and the raw and regularized coefficients of the prime-progression generating series, with nonnegativity, summability and bounds.
-/

section

namespace ChowlaAndTwinPrimeOverFqT

open UniqueFactorizationMonoid
open scoped Polynomial BigOperators Classical

variable {F : Type*} [Field F] [Finite F]

/-- The coprime Möbius coefficient divided by polynomial norm. -/
noncomputable def coprimeMobiusNormWeight (M f : F[X]) : ℝ :=
  if IsCoprime f M then (moebius f : ℝ) / (Nat.card F : ℝ) ^ f.natDegree else 0

omit [Finite F] in
/-- The coprime Möbius divisor sum is a product of zero-one local factors. -/
theorem tsum_coprime_moebius_divisors {f : F[X]} (hf : f.Monic) (M : F[X]) :
    (∑' D : monicDivisors f, if IsCoprime (D : F[X]) M then (moebius (D : F[X]) : ℝ) else 0) =
      ∏ P ∈ (normalizedFactors f).toFinset, if P ∣ M then (1 : ℝ) else 0 := by
  let w : F[X] → ℝ := fun D ↦ if IsCoprime D M then (moebius D : ℝ) else 0
  have hsupport : Function.support (fun D : monicDivisors f ↦ w D) ⊆
      {D | Squarefree (D : F[X])} := by
    intro D hD
    by_contra hns
    apply hD
    simp [w, moebius_of_not_squarefree hns]
  have hprod (s : Finset F[X]) (hs : ∀ P ∈ s, Irreducible P ∧ P.Monic) :
      w (∏ P ∈ s, P) = ∏ P ∈ s, if IsCoprime P M then (-1 : ℝ) else 0 := by
    rw [Finset.prod_ite_zero]
    simp only [← IsCoprime.prod_left_iff]
    unfold w
    split_ifs
    · rw [moebius_prod_monic_irreducible s hs]
      simp
    · rfl
  calc
    _ = ∑' D : {D : monicDivisors f // Squarefree (D : F[X])}, w D.val :=
      (tsum_subtype_eq_of_support_subset hsupport).symm
    _ = ∑' s : ↥((normalizedFactors f).toFinset.powerset), w (∏ P ∈ s.val, P) :=
      ((squarefreeMonicDivisorsEquivPowerset hf).symm.tsum_eq (fun D ↦ w D.val)).symm
    _ = ∑ s ∈ (normalizedFactors f).toFinset.powerset, w (∏ P ∈ s, P) :=
      Finset.tsum_subtype _ (fun s : Finset F[X] ↦ w (∏ P ∈ s, P))
    _ = ∑ s ∈ (normalizedFactors f).toFinset.powerset,
        ∏ P ∈ s, if IsCoprime P M then (-1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro s hs
      apply hprod
      intro P hP
      have hmem := (Polynomial.mem_normalizedFactors_iff hf.ne_zero).mp
        (Multiset.mem_toFinset.mp ((Finset.mem_powerset.mp hs) hP))
      exact ⟨hmem.1, hmem.2.1⟩
    _ = ∏ P ∈ (normalizedFactors f).toFinset,
        (1 + if IsCoprime P M then (-1 : ℝ) else 0) := (Finset.prod_one_add _).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro P hP
      have hPI := ((Polynomial.mem_normalizedFactors_iff hf.ne_zero).mp
        (Multiset.mem_toFinset.mp hP)).1
      by_cases hPM : P ∣ M
      · have hc : ¬ IsCoprime P M := fun hc ↦ hPI.not_isUnit (hc.isUnit_of_dvd hPM)
        simp [hPM, hc]
      · have hc : IsCoprime P M := (hPI.isCoprime_or_dvd M).resolve_right hPM
        simp [hPM, hc]

/-- Regularization keeps precisely the polynomials whose prime factors divide the modulus. -/
theorem regularized_coprimeMobiusNormWeight_eq {f : F[X]} (hf : f.Monic) (M : F[X]) :
    regularizedPolynomialWeight (coprimeMobiusNormWeight M) f =
      if ∀ P ∈ (normalizedFactors f).toFinset, P ∣ M
      then ((Nat.card F : ℝ) ^ f.natDegree)⁻¹ else 0 := by
  have hq : (Nat.card F : ℝ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := F)).ne'
  rw [regularizedPolynomialWeight]
  have hterm (D : monicDivisors f) :
      coprimeMobiusNormWeight M D * (Nat.card F : ℝ) ^ (D : F[X]).natDegree =
        if IsCoprime (D : F[X]) M then (moebius (D : F[X]) : ℝ) else 0 := by
    simp only [coprimeMobiusNormWeight]
    split_ifs <;> simp [hq]
  simp_rw [hterm]
  rw [tsum_coprime_moebius_divisors hf, Finset.prod_ite_zero]
  split_ifs <;> simp

/-- These regularized coefficients are nonnegative. -/
theorem regularized_coprimeMobiusNormWeight_nonneg {f : F[X]} (hf : f.Monic) (M : F[X]) :
    0 ≤ regularizedPolynomialWeight (coprimeMobiusNormWeight M) f := by
  rw [regularized_coprimeMobiusNormWeight_eq hf]
  split_ifs <;> positivity

/-- The absolute totient-regularized coefficients dominate the norm-regularized ones. -/
theorem regularized_coprimeMobiusNormWeight_le_norm {f : F[X]} (hf : f.Monic) (M : F[X]) :
    regularizedPolynomialWeight (coprimeMobiusNormWeight M) f ≤
      ‖regularizedPolynomialWeight (coprimeMobiusTotientWeight M) f‖ := by
  rw [regularized_coprimeMobiusNormWeight_eq hf]
  split_ifs with h
  · rw [regularized_coprimeMobiusTotientWeight_eq_prod hf]
    simp only [Finset.prod_congr rfl (fun P hP ↦ ite_eq_left (h P hP)), Finset.prod_const_one,
      mul_one, Real.norm_of_nonneg (by positivity : 0 ≤ ((Nat.card F : ℝ) ^ f.natDegree)⁻¹)]
    exact le_rfl
  · exact norm_nonneg _

/-- Absolute weighted summability holds for every weight below the field cardinality. -/
theorem summable_weighted_regularized_coprimeMobiusNormWeight {M : F[X]} (hM : M ≠ 0)
    {z : ℝ} (hz : 0 ≤ z) (hzq : z < Nat.card F) :
    Summable (fun f : {f : F[X] // f.Monic} ↦
      regularizedPolynomialWeight (coprimeMobiusNormWeight M) f.val * z ^ f.val.natDegree) := by
  apply Summable.of_nonneg_of_le
    (fun f ↦ mul_nonneg (regularized_coprimeMobiusNormWeight_nonneg f.property M) (pow_nonneg hz _))
    (fun f ↦ mul_le_mul_of_nonneg_right
      (regularized_coprimeMobiusNormWeight_le_norm f.property M) (pow_nonneg hz _))
    (summable_norm_weighted_regularizedPolynomialWeight hM hz hzq)

/-- Raw degree coefficients for prime progressions. -/
noncomputable def rawPrimeProgressionCoefficient (M : F[X]) (n : ℕ) : ℝ :=
  ∑' f : MonicDegree F n, coprimeMobiusNormWeight M f

/-- Regularized degree coefficients for prime progressions. -/
noncomputable def regularizedPrimeProgressionCoefficient (M : F[X]) (n : ℕ) : ℝ :=
  ∑' f : MonicDegree F n, regularizedPolynomialWeight (coprimeMobiusNormWeight M) f

/-- The raw progression coefficient is the first difference of the regularized sequence. -/
theorem rawPrimeProgressionCoefficient_succ (M : F[X]) (n : ℕ) :
    rawPrimeProgressionCoefficient M (n + 1) =
      regularizedPrimeProgressionCoefficient M (n + 1) - regularizedPrimeProgressionCoefficient M n :=
  (tsum_regularizedPolynomialWeight_succ_sub _ _).symm

/-- The local geometric factor of the progression generating series. -/
noncomputable def primeProgressionEulerFactor (M : F[X]) (z : ℝ) (P : primes F) : ℝ :=
  if (P : F[X]) ∣ M then (1 - z ^ (P : F[X]).natDegree / ‖P‖)⁻¹ else 1

/-- A weighted coefficient factors into independent prime-power contributions. -/
theorem weighted_regularized_coprimeMobiusNormWeight_prod (f : {f : F[X] // f.Monic})
    (M : F[X]) (z : ℝ) :
    regularizedPolynomialWeight (coprimeMobiusNormWeight M) f.val * z ^ f.val.natDegree =
      ∏ pe ∈ monicPrimePowerLabels f,
        (if pe.1.val ∣ M then (1 : ℝ) else 0) *
          (z ^ pe.1.val.natDegree / ‖pe.1‖) ^ (pe.2 : ℕ) := by
  have hpow : (∏ pe ∈ monicPrimePowerLabels f,
      (z ^ pe.1.val.natDegree / ‖pe.1‖) ^ (pe.2 : ℕ)) =
      (z / (Nat.card F : ℝ)) ^ f.val.natDegree := by
    simp_rw [norm_prime_eq_pow_natDegree, ← div_pow, ← pow_mul]
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    simpa only [Nat.mul_comm] using sum_monicPrimePowerLabels_degree f
  have hsign : (∏ pe ∈ monicPrimePowerLabels f, if pe.1.val ∣ M then (1 : ℝ) else 0) =
      ∏ P ∈ (normalizedFactors f.val).toFinset, if P ∣ M then (1 : ℝ) else 0 := by
    rw [monicPrimePowerLabels, Finset.prod_map]
    exact Finset.prod_attach (normalizedFactors f.val).toFinset
      (fun P : F[X] ↦ if P ∣ M then (1 : ℝ) else 0)
  rw [Finset.prod_mul_distrib, hsign, hpow, Finset.prod_ite_zero,
    regularized_coprimeMobiusNormWeight_eq f.property]
  split_ifs <;> simp [div_eq_mul_inv, mul_pow, inv_pow, mul_comm]

/-- The local positive-exponent sum is the local Euler factor minus one. -/
theorem hasSum_primeProgressionEulerFactor (M : F[X]) (P : primes F)
    {z : ℝ} (hz : 0 ≤ z) (hzq : z < Nat.card F) :
    HasSum (fun e : ℕ+ ↦ (if P.val ∣ M then (1 : ℝ) else 0) *
      (z ^ P.val.natDegree / ‖P‖) ^ (e : ℕ)) (primeProgressionEulerFactor M z P - 1) := by
  let r := z ^ P.val.natDegree / ‖P‖
  have hr : 0 ≤ r := div_nonneg (pow_nonneg hz _) (zero_lt_one.trans (one_lt_norm_prime P)).le
  have hd := regularizedEulerFactor_denominator_lower P hz hzq
  have hden : 0 < 1 - r := hd.1.trans_le hd.2
  have hr1 : r < 1 := by linarith
  by_cases hPM : P.val ∣ M
  · simp only [hPM, ite_true, one_mul, primeProgressionEulerFactor]
    convert hasSum_pnat_geometric hr hr1 using 1
    dsimp [r] at *
    field_simp
    ring
  · simpa only [hPM, ite_false, zero_mul, primeProgressionEulerFactor, sub_self] using
      (hasSum_zero : HasSum (fun _ : ℕ+ ↦ (0 : ℝ)) 0)

/-- The full weighted generating sum has its Euler product. -/
theorem hasProd_primeProgressionEulerFactor {M : F[X]} (hM : M ≠ 0)
    {z : ℝ} (hz : 0 ≤ z) (hzq : z < Nat.card F) :
    HasProd (primeProgressionEulerFactor M z)
      (∑' f : {f : F[X] // f.Monic},
        regularizedPolynomialWeight (coprimeMobiusNormWeight M) f.val * z ^ f.val.natDegree) := by
  have hsum := summable_weighted_regularized_coprimeMobiusNormWeight hM hz hzq
  have hsig := (primeSupportEquivMonic (F := F)).hasSum_iff.mpr hsum.hasSum
  have hsummable := hsum.comp_injective (primeSupportProduct_injective (F := F))
  have heq (s : Finset (primes F)) (e : s → ℕ+) :
      regularizedPolynomialWeight (coprimeMobiusNormWeight M) (primeSupportProduct s e).val *
        z ^ (primeSupportProduct s e).val.natDegree =
      ∏ P : s, (if P.val.val ∣ M then (1 : ℝ) else 0) *
        (z ^ P.val.val.natDegree / ‖P.val‖) ^ (e P : ℕ) := by
    rw [weighted_regularized_coprimeMobiusNormWeight_prod,
      monicPrimePowerLabels_primeSupportProduct, Finset.prod_image]
    intro a ha b hb hab
    exact Subtype.ext (congrArg Prod.fst hab)
  have hlocal (s : Finset (primes F)) :
      HasSum (fun e : s → ℕ+ ↦
        regularizedPolynomialWeight (coprimeMobiusNormWeight M) (primeSupportProduct s e).val *
          z ^ (primeSupportProduct s e).val.natDegree)
        (∏ P ∈ s, (primeProgressionEulerFactor M z P - 1)) := by
    have hs := hsummable.sigma_factor s
    have ht := hs.hasSum
    have hvalue : (∑' e : s → ℕ+,
        regularizedPolynomialWeight (coprimeMobiusNormWeight M) (primeSupportProduct s e).val *
          z ^ (primeSupportProduct s e).val.natDegree) =
        ∏ P ∈ s, (primeProgressionEulerFactor M z P - 1) := by
      simp only [Function.comp_def, heq] at hs ⊢
      rw [tsum_finite_independent_prod
        (fun P : s ↦ fun e : ℕ+ ↦ (if P.val.val ∣ M then (1 : ℝ) else 0) *
          (z ^ P.val.val.natDegree / ‖P.val‖) ^ (e : ℕ))
        (fun P ↦ (hasSum_primeProgressionEulerFactor M P.val hz hzq).summable) hs]
      simp_rw [(fun P : primes F ↦ (hasSum_primeProgressionEulerFactor M P hz hzq).tsum_eq)]
      exact Finset.prod_coe_sort s (fun P : primes F ↦ primeProgressionEulerFactor M z P - 1)
    rw [← hvalue]
    exact ht
  have hp := hasProd_one_add_of_hasSum_prod (hsig.sigma hlocal)
  convert hp using 1
  all_goals try rfl
  funext P
  ring

/-- Only the finitely many prime divisors of the modulus occur in the generating function. -/
theorem tsum_weighted_regularized_coprimeMobiusNormWeight {M : F[X]} (hM : M ≠ 0)
    {z : ℝ} (hz : 0 ≤ z) (hzq : z < Nat.card F) :
    (∑' f : {f : F[X] // f.Monic},
      regularizedPolynomialWeight (coprimeMobiusNormWeight M) f.val * z ^ f.val.natDegree) =
      ∏ P ∈ (finite_prime_divisors hM).toFinset,
        (1 - z ^ (P : F[X]).natDegree / ‖P‖)⁻¹ := by
  have hp : HasProd (primeProgressionEulerFactor M z)
      (∏ P ∈ (finite_prime_divisors hM).toFinset, primeProgressionEulerFactor M z P) := by
    apply hasProd_prod_of_ne_finset_one
    intro P hP
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hP
    simp [primeProgressionEulerFactor, hP]
  rw [(hasProd_primeProgressionEulerFactor hM hz hzq).unique hp]
  apply Finset.prod_congr rfl
  intro P hP
  have hd : P.val ∣ M := by simpa only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hP
  simp [primeProgressionEulerFactor, hd]

/-- Prime-divisor products can be indexed by normalized polynomial factors. -/
theorem prod_prime_divisors_eq_normalizedFactors {M : F[X]} (hM : M ≠ 0) (w : F[X] → ℝ) :
    (∏ P ∈ (finite_prime_divisors hM).toFinset, w P.val) =
      ∏ P ∈ (normalizedFactors M).toFinset, w P := by
  apply Finset.prod_bij (fun P _ ↦ P.val)
  · intro P hP
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_normalizedFactors_iff hM).mpr
    exact ⟨P.property.2, P.property.1, by simpa using hP⟩
  · intro P hP Q hQ heq
    exact Subtype.ext heq
  · intro P hP
    have hp := (Polynomial.mem_normalizedFactors_iff hM).mp (Multiset.mem_toFinset.mp hP)
    exact ⟨⟨P, hp.2.1, hp.1⟩, by simpa using hp.2.2, rfl⟩
  · intro P hP
    rfl

/-- The finite generating product in polynomial-factor notation. -/
theorem tsum_weighted_regularized_coprimeMobiusNormWeight_eq_prod {M : F[X]} (hM : M ≠ 0)
    {z : ℝ} (hz : 0 ≤ z) (hzq : z < Nat.card F) :
    (∑' f : {f : F[X] // f.Monic},
      regularizedPolynomialWeight (coprimeMobiusNormWeight M) f.val * z ^ f.val.natDegree) =
      ∏ P ∈ (normalizedFactors M).toFinset,
        (1 - (z / (Nat.card F : ℝ)) ^ P.natDegree)⁻¹ := by
  rw [tsum_weighted_regularized_coprimeMobiusNormWeight hM hz hzq]
  simp_rw [norm_prime_eq_pow_natDegree, ← div_pow]
  exact prod_prime_divisors_eq_normalizedFactors hM
    (fun P : F[X] ↦ (1 - (z / (Nat.card F : ℝ)) ^ P.natDegree)⁻¹)

/-- The total regularized mass at weight one is the reciprocal totient density. -/
theorem tsum_regularized_coprimeMobiusNormWeight {M : F[X]} (hM : M.Monic)
    (hMs : Squarefree M) :
    (∑' f : {f : F[X] // f.Monic}, regularizedPolynomialWeight (coprimeMobiusNormWeight M) f.val) =
      (Nat.card F : ℝ) ^ M.natDegree / (polynomialTotient M : ℝ) := by
  let := Fintype.ofFinite F
  have hq : (1 : ℝ) < Nat.card F := by
    exact_mod_cast (show 1 < Nat.card F by
      simpa only [Nat.card_eq_fintype_card] using Fintype.one_lt_card (α := F))
  have he := tsum_weighted_regularized_coprimeMobiusNormWeight_eq_prod hM.ne_zero
    (show (0 : ℝ) ≤ 1 by norm_num) hq
  simp only [one_pow, mul_one] at he
  rw [he]
  have hprops (P : F[X]) (hP : P ∈ (normalizedFactors M).toFinset) :
      Irreducible P ∧ P.Monic := by
    have hp := (Polynomial.mem_normalizedFactors_iff hM.ne_zero).mp (Multiset.mem_toFinset.mp hP)
    exact ⟨hp.1, hp.2.1⟩
  have hdegree : (∑ P ∈ (normalizedFactors M).toFinset, P.natDegree) = M.natDegree := by
    rw [← Polynomial.natDegree_prod_of_monic _ _ (fun P hP ↦ (hprops P hP).2),
      prod_distinct_normalizedFactors_of_squarefree hM hMs]
  calc
    _ = ∏ P ∈ (normalizedFactors M).toFinset,
        (Nat.card F : ℝ) ^ P.natDegree / (polynomialTotient P : ℝ) := by
      apply Finset.prod_congr rfl
      intro P hP
      have hφ : (polynomialTotient P : ℝ) = (Nat.card F : ℝ) ^ P.natDegree - 1 := by
        rw [polynomialTotient_of_irreducible (hprops P hP).1,
          Nat.cast_sub (Nat.one_le_pow _ _ (Nat.card_pos (α := F))), Nat.cast_pow, Nat.cast_one]
      rw [hφ, div_pow, one_pow]
      have hn : (Nat.card F : ℝ) ^ P.natDegree ≠ 0 := pow_ne_zero _ (by linarith)
      rw [one_sub_div hn, inv_div]
    _ = _ := by
      rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hdegree, ← Nat.cast_prod,
        ← polynomialTotient_prod_monic_irreducible _ hprops,
        prod_distinct_normalizedFactors_of_squarefree hM hMs]

/-- Any fixed exponential of the number of distinct factors has subexponential degree growth. -/
theorem pow_card_normalizedFactors_le_const_pow {a B : ℝ} (ha : 1 < a) (hB : 1 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : F[X]), f ≠ 0 →
      B ^ (normalizedFactors f).toFinset.card ≤ C * a ^ f.natDegree := by
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt B ha
  let : Finite (Polynomial.degreeLT F K) :=
    Finite.of_equiv (Fin K → F) (Polynomial.degreeLTEquiv F K).toEquiv.symm
  let S : Finset F[X] := (Set.toFinite (Polynomial.degreeLT F K : Set F[X])).toFinset
  refine ⟨B ^ S.card, pow_pos (by linarith) _, fun f hf ↦ ?_⟩
  let T := (normalizedFactors f).toFinset
  let m : F[X] → ℕ := fun P ↦ (normalizedFactors f).count P
  have hm (P : F[X]) (hP : P ∈ T) : 0 < m P :=
    Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hP)
  have hterm (P : F[X]) (hP : P ∈ T) :
      B ≤ (if P.natDegree < K then B else 1) * a ^ (m P * P.natDegree) := by
    by_cases hsmall : P.natDegree < K
    · rw [ite_eq_left hsmall]
      exact le_mul_of_one_le_right (by linarith) (one_le_pow₀ ha.le)
    · rw [ite_eq_right hsmall, one_mul]
      exact hK.le.trans (pow_le_pow_right₀ ha.le
        ((Nat.le_of_not_gt hsmall).trans (Nat.le_mul_of_pos_left _ (hm P hP))))
  have hsmall : (T.filter (fun P ↦ P.natDegree < K)).card ≤ S.card := by
    apply Finset.card_le_card
    intro P hP
    have hp := Finset.mem_filter.mp hP
    apply (Set.Finite.mem_toFinset _).mpr
    apply Polynomial.mem_degreeLT.mpr
    exact (Polynomial.natDegree_lt_iff_degree_lt
      ((Polynomial.mem_normalizedFactors_iff hf).mp (Multiset.mem_toFinset.mp hp.1)).1.ne_zero).mp hp.2
  have hsum : (∑ P ∈ T, m P * P.natDegree) = f.natDegree := sum_count_mul_natDegree hf
  calc
    _ = ∏ _P ∈ T, B := (Finset.prod_const B).symm
    _ ≤ ∏ P ∈ T, (if P.natDegree < K then B else 1) * a ^ (m P * P.natDegree) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ by linarith) hterm
    _ = B ^ (T.filter (fun P ↦ P.natDegree < K)).card * a ^ f.natDegree := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum,
        Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    _ ≤ B ^ S.card * a ^ f.natDegree :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB hsmall) (by positivity)

/-- The weighted generating total grows subexponentially in the modulus degree, uniformly. -/
theorem weighted_primeProgression_mass_le_const_pow {a z : ℝ} (ha : 1 < a)
    (hz : 0 ≤ z) (hzq : z < Nat.card F) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : F[X], M ≠ 0 →
      (∑' f : {f : F[X] // f.Monic},
        regularizedPolynomialWeight (coprimeMobiusNormWeight M) f.val * z ^ f.val.natDegree) ≤
        C * a ^ M.natDegree := by
  have hq : (0 : ℝ) < Nat.card F := by exact_mod_cast (Nat.card_pos (α := F))
  have hden : 0 < 1 - z / (Nat.card F : ℝ) := sub_pos.mpr ((div_lt_one hq).mpr hzq)
  have hB : 1 ≤ (1 - z / (Nat.card F : ℝ))⁻¹ :=
    (one_le_inv₀ hden).mpr (by linarith [div_nonneg hz hq.le])
  obtain ⟨C, hC, hbound⟩ := pow_card_normalizedFactors_le_const_pow (F := F) ha hB
  refine ⟨C, hC, fun M hM ↦ ?_⟩
  rw [tsum_weighted_regularized_coprimeMobiusNormWeight_eq_prod hM hz hzq]
  calc
    _ ≤ ∏ _P ∈ (normalizedFactors M).toFinset, (1 - z / (Nat.card F : ℝ))⁻¹ := by
      apply Finset.prod_le_prod₀
      · intro P hP
        have hp := (Polynomial.mem_normalizedFactors_iff hM).mp (Multiset.mem_toFinset.mp hP)
        have hd := regularizedEulerFactor_denominator_lower (⟨P, hp.2.1, hp.1⟩ : primes F) hz hzq
        simp only [norm_prime_eq_pow_natDegree, ← div_pow] at hd
        exact inv_nonneg.mpr (hd.1.trans_le hd.2).le
      · intro P hP
        have hp := (Polynomial.mem_normalizedFactors_iff hM).mp (Multiset.mem_toFinset.mp hP)
        have hd := regularizedEulerFactor_denominator_lower (⟨P, hp.2.1, hp.1⟩ : primes F) hz hzq
        simp only [norm_prime_eq_pow_natDegree, ← div_pow] at hd
        exact inv_anti₀ hden hd.2
    _ ≤ C * a ^ M.natDegree := by rw [Finset.prod_const]; exact hbound M hM

/-- Grouping the nonnegative weighted progression coefficients preserves summability. -/
theorem summable_weighted_regularizedPrimeProgressionCoefficient {M : F[X]} (hM : M ≠ 0)
    {z : ℝ} (hz : 0 ≤ z) (hzq : z < Nat.card F) :
    Summable (fun n : ℕ ↦ regularizedPrimeProgressionCoefficient M n * z ^ n) := by
  have hs := (summable_weighted_regularized_coprimeMobiusNormWeight hM hz hzq).comp_injective
    (monicDegree_sigma_forget_injective (F := F))
  convert hs.sigma using 1
  all_goals try rfl
  funext n
  change regularizedPrimeProgressionCoefficient M n * z ^ n =
    ∑' f : MonicDegree F n,
      regularizedPolynomialWeight (coprimeMobiusNormWeight M) f.val * z ^ f.val.natDegree
  simp_rw [show ∀ f : MonicDegree F n, f.val.natDegree = n from fun f ↦ f.property.2]
  exact tsum_mul_right.symm

/-- The weighted degree series is the same total as the polynomial series. -/
theorem tsum_weighted_regularizedPrimeProgressionCoefficient {M : F[X]} (hM : M ≠ 0)
    {z : ℝ} (hz : 0 ≤ z) (hzq : z < Nat.card F) :
    (∑' n : ℕ, regularizedPrimeProgressionCoefficient M n * z ^ n) =
      ∑' f : {f : F[X] // f.Monic},
        regularizedPolynomialWeight (coprimeMobiusNormWeight M) f.val * z ^ f.val.natDegree := by
  let E : (Σ n : ℕ, MonicDegree F n) ≃ {f : F[X] // f.Monic} :=
    Equiv.ofBijective (fun s ↦ ⟨s.2.val,s.2.property.1⟩)
      ⟨monicDegree_sigma_forget_injective,
        fun f ↦ ⟨⟨f.val.natDegree,⟨f.val,f.property,rfl⟩⟩,rfl⟩⟩
  have hs := (summable_weighted_regularized_coprimeMobiusNormWeight hM hz hzq).comp_injective E.injective
  simp only [Function.comp_def] at hs
  rw [← E.tsum_eq, hs.tsum_sigma]
  apply tsum_congr
  intro n
  change regularizedPrimeProgressionCoefficient M n * z ^ n =
    ∑' f : MonicDegree F n,
      regularizedPolynomialWeight (coprimeMobiusNormWeight M) f.val * z ^ f.val.natDegree
  simp_rw [show ∀ f : MonicDegree F n, f.val.natDegree = n from fun f ↦ f.property.2]
  exact tsum_mul_right.symm

/-- All regularized degree coefficients are nonnegative. -/
theorem regularizedPrimeProgressionCoefficient_nonneg (M : F[X]) (n : ℕ) :
    0 ≤ regularizedPrimeProgressionCoefficient M n :=
  tsum_nonneg (fun f ↦ regularized_coprimeMobiusNormWeight_nonneg f.property.1 M)

/-- Exact total of the degree sequence, including a degree-zero modulus. -/
theorem tsum_regularizedPrimeProgressionCoefficient {M : F[X]} (hM : M.Monic)
    (hMs : Squarefree M) :
    (∑' n : ℕ, regularizedPrimeProgressionCoefficient M n) =
      (Nat.card F : ℝ) ^ M.natDegree / (polynomialTotient M : ℝ) := by
  let := Fintype.ofFinite F
  have hq : (1 : ℝ) < Nat.card F := by
    exact_mod_cast (show 1 < Nat.card F by
      simpa only [Nat.card_eq_fintype_card] using Fintype.one_lt_card (α := F))
  have he := tsum_weighted_regularizedPrimeProgressionCoefficient hM.ne_zero
    (show (0 : ℝ) ≤ 1 by norm_num) hq
  simpa only [one_pow, mul_one, tsum_regularized_coprimeMobiusNormWeight hM hMs] using he

/-- Explicit geometric coefficient bound with one constant for all nonzero moduli. -/
theorem regularizedPrimeProgressionCoefficient_le_const_pow {a z : ℝ} (ha : 1 < a)
    (hz : 0 < z) (hzq : z < Nat.card F) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : F[X], M ≠ 0 → ∀ n : ℕ,
      ‖regularizedPrimeProgressionCoefficient M n‖ ≤ C * a ^ M.natDegree * z⁻¹ ^ n := by
  obtain ⟨C, hC, hmass⟩ := weighted_primeProgression_mass_le_const_pow (F := F) ha hz.le hzq
  refine ⟨C, hC, fun M hM n ↦ ?_⟩
  have hs : Summable (fun n : ℕ ↦ z ^ n * ‖regularizedPrimeProgressionCoefficient M n‖) := by
    simpa only [Real.norm_of_nonneg (regularizedPrimeProgressionCoefficient_nonneg M _), mul_comm]
      using summable_weighted_regularizedPrimeProgressionCoefficient hM hz.le hzq
  have hb := norm_le_of_weighted_summable (regularizedPrimeProgressionCoefficient M) hz hs n
  have he : (∑' n : ℕ, z ^ n * ‖regularizedPrimeProgressionCoefficient M n‖) =
      ∑' f : {f : F[X] // f.Monic},
        regularizedPolynomialWeight (coprimeMobiusNormWeight M) f.val * z ^ f.val.natDegree := by
    simp only [Real.norm_of_nonneg (regularizedPrimeProgressionCoefficient_nonneg M _), mul_comm]
    exact tsum_weighted_regularizedPrimeProgressionCoefficient hM hz.le hzq
  rw [he] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (hmass M hM) (by positivity))

/-- Uniform quantitative Proposition 5.2, in terms of the normalized raw coefficients. -/
theorem primeProgressionCoefficient_error_bound (η : ℝ) (hη : 0 < η) :
    ∃ D : ℝ, 0 < D ∧ ∀ M : F[X], M.Monic → Squarefree M → ∀ d : ℕ,
      ‖(∑ k ∈ Finset.range (d + 1), (k : ℝ) * rawPrimeProgressionCoefficient M k) +
        (Nat.card F : ℝ) ^ M.natDegree / (polynomialTotient M : ℝ)‖ ≤
          D * (Nat.card F : ℝ) ^ (η * ((M.natDegree : ℝ) + d) - d) := by
  let := Fintype.ofFinite F
  let q : ℝ := Nat.card F
  have hq : 1 < q := by
    dsimp [q]
    exact_mod_cast (show 1 < Nat.card F by
      simpa only [Nat.card_eq_fintype_card] using Fintype.one_lt_card (α := F))
  have hq0 : 0 < q := zero_lt_one.trans hq
  let α : ℝ := min η 1 / 2
  have hα : 0 < α := div_pos (lt_min hη (by norm_num)) (by norm_num)
  have hα1 : α ≤ 1 / 2 := div_le_div_of_nonneg_right (min_le_right η 1) (by norm_num)
  have hαη : 2 * α ≤ η := by dsimp [α]; linarith [min_le_left η 1]
  let a : ℝ := q ^ α
  let z : ℝ := q ^ (1 - α)
  have ha : 1 < a := Real.one_lt_rpow hq hα
  have hz : 1 < z := Real.one_lt_rpow hq (by linarith)
  have hzq : z < Nat.card F := by
    change q ^ (1 - α) < q
    simpa only [Real.rpow_one] using (Real.rpow_lt_rpow_of_exponent_lt hq (by linarith : 1 - α < 1))
  let r : ℝ := z⁻¹
  have hr : 0 < r := inv_pos.mpr (zero_lt_one.trans hz)
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ hz
  let K : ℝ := (1 - r)⁻¹
  have hK : 0 < K := inv_pos.mpr (sub_pos.mpr hr1)
  obtain ⟨C, hC, hcoeff⟩ := regularizedPrimeProgressionCoefficient_le_const_pow (F := F)
    ha (zero_lt_one.trans hz) hzq
  obtain ⟨B, hB, hlin⟩ := exists_const_succ_le_pow ha
  let D : ℝ := C * B * (1 + K)
  refine ⟨D, mul_pos (mul_pos hC (by linarith)) (by linarith), fun M hM hMs d ↦ ?_⟩
  have he := norm_weighted_difference_error_le (rawPrimeProgressionCoefficient M)
    (regularizedPrimeProgressionCoefficient M) (rawPrimeProgressionCoefficient_succ M)
    hr.le hr1 (hcoeff M hM.ne_zero) d
  rw [tsum_regularizedPrimeProgressionCoefficient hM hMs] at he
  have hpoly : (d : ℝ) + K ≤ B * (1 + K) * a ^ d := by
    have hlin' := mul_le_mul_of_nonneg_left (hlin d) (by linarith : 0 ≤ 1 + K)
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith
  have hexp : a ^ M.natDegree * a ^ d * r ^ d =
      q ^ (α * (M.natDegree : ℝ) + (2 * α - 1) * (d : ℝ)) := by
    dsimp [a, r, z]
    rw [← Real.rpow_neg hq0.le]
    simp_rw [← Real.rpow_mul_natCast hq0.le]
    rw [← Real.rpow_add hq0, ← Real.rpow_add hq0]
    congr 1
    ring
  calc
    _ ≤ C * a ^ M.natDegree * (d : ℝ) * r ^ d +
        (C * a ^ M.natDegree / (1 - r)) * r ^ d := he
    _ = C * a ^ M.natDegree * ((d : ℝ) + K) * r ^ d := by dsimp [K]; ring
    _ ≤ C * a ^ M.natDegree * (B * (1 + K) * a ^ d) * r ^ d := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpoly (by positivity)) (pow_nonneg hr.le _)
    _ = D * (a ^ M.natDegree * a ^ d * r ^ d) := by dsimp [D]; ring
    _ = D * q ^ (α * (M.natDegree : ℝ) + (2 * α - 1) * (d : ℝ)) := by rw [hexp]
    _ ≤ D * q ^ (η * ((M.natDegree : ℝ) + d) - d) := by
      apply mul_le_mul_of_nonneg_left _ (by dsimp [D]; positivity)
      apply Real.rpow_le_rpow_of_exponent_le hq.le
      have hm : (0 : ℝ) ≤ M.natDegree := Nat.cast_nonneg _
      have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
      have h1 := mul_le_mul_of_nonneg_right hαη hd
      have h2 := mul_le_mul_of_nonneg_right (show α ≤ η by linarith) hm
      nlinarith

omit [Finite F] in
/-- Unfolding the raw progression coefficients gives the coprime Möbius sums. -/
theorem rawPrimeProgressionCoefficient_eq (M : F[X]) (n : ℕ) :
    rawPrimeProgressionCoefficient M n = (Nat.card F : ℝ) ^ (-(n : ℝ)) *
      ∑' A : MonicDegree F n, if IsCoprime (A : F[X]) M then (moebius (A : F[X]) : ℝ) else 0 := by
  rw [rawPrimeProgressionCoefficient, ← tsum_mul_left]
  apply tsum_congr
  intro A
  rw [coprimeMobiusNormWeight, A.property.2]
  rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ Nat.card F), Real.rpow_natCast]
  split_ifs <;> simp [div_eq_mul_inv, mul_comm]

/-- Proposition 5.2 with a constant chosen before the squarefree monic modulus and cutoff. -/
theorem primeProgression_moebius_sum_error_bound (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : F[X], M.Monic → Squarefree M → ∀ d : ℕ,
      ‖(∑ k ∈ Finset.range (d + 1), (k : ℝ) * (Nat.card F : ℝ) ^ (-(k : ℝ)) *
        ∑' A : MonicDegree F k,
          if IsCoprime (A : F[X]) M then (moebius (A : F[X]) : ℝ) else 0) +
        (Nat.card F : ℝ) ^ M.natDegree / (polynomialTotient M : ℝ)‖ ≤
          C * (Nat.card F : ℝ) ^ (η * ((M.natDegree : ℝ) + d) - d) := by
  simpa only [rawPrimeProgressionCoefficient_eq, mul_assoc] using
    primeProgressionCoefficient_error_bound (F := F) η hη

end ChowlaAndTwinPrimeOverFqT
