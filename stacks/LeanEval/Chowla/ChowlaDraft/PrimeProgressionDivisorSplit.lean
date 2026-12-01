import Mathlib
import LeanEval.Chowla.ChowlaDraft.BadResidues
import LeanEval.Chowla.ChowlaDraft.PrimeProgressionCoefficients
import LeanEval.Chowla.ChowlaDraft.WeightedTwinDivisorSplit

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Divisor splitting for prime progressions

Counts factorizations of polynomials in progressions, `primeProgressionFactorCount`, and builds the bijection between monic polynomials of degree `d` in an affine progression and a divisor-splitting model.
-/

section

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial UniqueFactorizationMonoid
open scoped Polynomial BigOperators Classical

variable {F : Type*} [Field F]

/-- A coprime coefficient can be inverted in every polynomial congruence. -/
theorem exists_inverse_progression_residue {A M : F[X]} (hAM : IsCoprime A M) (a : F[X]) :
    ∃ b : F[X], ∀ B : F[X], M ∣ A * B - a ↔ M ∣ B - b := by
  obtain ⟨u, v, huv⟩ := hAM
  refine ⟨u * a, fun B ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · have he : B - u * a = u * (A * B - a) + M * (v * B) := by
      calc
        _ = (u * A + v * M) * B - u * a := by rw [huv]; ring
        _ = _ := by ring
    rw [he]
    exact dvd_add (dvd_mul_of_dvd_right h u) (dvd_mul_right M _)
  · have he : A * B - a = A * (B - u * a) + M * (-v * a) := by
      calc
        _ = A * B - (u * A + v * M) * a := by rw [huv]; ring
        _ = _ := by ring
    rw [he]
    exact dvd_add (dvd_mul_of_dvd_right h A) (dvd_mul_right M _)

/-- Every factor in a coprime residue class is coprime to the modulus. -/
theorem isCoprime_of_mul_congr {A B M a : F[X]} (ha : IsCoprime a M)
    (hcong : M ∣ A * B - a) : IsCoprime A M := by
  obtain ⟨c, hc⟩ := hcong
  have he : A * B = a + M * c := by rw [← hc]; ring
  have hab : IsCoprime (A * B) M := he ▸ ha.add_mul_left_left c
  exact hab.of_isCoprime_of_dvd_left (dvd_mul_right A B)

/-- Number of complementary monic factors in a fixed multiplicative residue class. -/
noncomputable def primeProgressionFactorCount (M a A : F[X]) (n : ℕ) : ℕ :=
  Nat.card {B : MonicDegree F n // M ∣ A * (B : F[X]) - a}

/-- Above the modulus degree, a coprime factor has the exact expected number of complements. -/
theorem primeProgressionFactorCount_of_coprime {M A : F[X]} (hM : M.Monic)
    (hAM : IsCoprime A M) (a : F[X]) {n : ℕ} (hn : M.natDegree ≤ n) :
    primeProgressionFactorCount M a A n = Nat.card F ^ (n - M.natDegree) := by
  obtain ⟨b, hb⟩ := exists_inverse_progression_residue hAM a
  let E : {B : MonicDegree F n // M ∣ A * (B : F[X]) - a} ≃
      {B : F[X] // B.Monic ∧ B.natDegree = n ∧ M ∣ B + (-b)} := {
    toFun := fun B ↦ ⟨B.val.val, B.val.property.1, B.val.property.2,
      by simpa only [sub_eq_add_neg] using (hb B.val).mp B.property⟩
    invFun := fun B ↦ ⟨⟨B.val, B.property.1, B.property.2.1⟩,
      (hb B.val).mpr (by simpa only [sub_eq_add_neg] using B.property.2.2)⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }
  exact (Nat.card_congr E).trans ((Nat.card_coe_set_eq _).trans (ncard_monic_dvd_add hM hn (-b)))

/-- A noncoprime factor cannot occur in a coprime progression. -/
theorem primeProgressionFactorCount_of_not_coprime {M a A : F[X]} (ha : IsCoprime a M)
    (hAM : ¬ IsCoprime A M) (n : ℕ) : primeProgressionFactorCount M a A n = 0 := by
  have : IsEmpty {B : MonicDegree F n // M ∣ A * (B : F[X]) - a} :=
    ⟨fun B ↦ hAM (isCoprime_of_mul_congr ha B.property)⟩
  simp [primeProgressionFactorCount]

/-- Exact complementary-factor count throughout the small-divisor range. -/
theorem primeProgressionFactorCount_small {M a A : F[X]} (hM : M.Monic)
    (ha : IsCoprime a M) {d k : ℕ} (hk : k ≤ d) :
    primeProgressionFactorCount M a A (M.natDegree + d - k) =
      if IsCoprime A M then Nat.card F ^ (d - k) else 0 := by
  split_ifs with hAM
  · rw [primeProgressionFactorCount_of_coprime hM hAM a (by omega)]
    congr 1
    omega
  · exact primeProgressionFactorCount_of_not_coprime ha hAM _

/-- A low-degree offset preserves the degree and monicity of an affine polynomial. -/
theorem monicDegree_affine {M a : F[X]} (hM : M.Monic) {d : ℕ}
    (ha : a.degree < (M.natDegree + d : ℕ)) (g : MonicDegree F d) :
    (a + g.val * M).Monic ∧ (a + g.val * M).natDegree = M.natDegree + d := by
  have hgM := g.property.1.mul hM
  have hd : (g.val * M).natDegree = M.natDegree + d := by
    rw [natDegree_mul g.property.1.ne_zero hM.ne_zero, g.property.2, Nat.add_comm]
  have hlt : a.degree < (g.val * M).degree := by rw [degree_eq_natDegree hgM.ne_zero, hd]; exact ha
  exact ⟨hgM.add_of_right hlt, (natDegree_add_eq_right_of_degree_lt hlt).trans hd⟩

/-- Monic affine quotients enumerate exactly one residue class in the resulting monic stratum. -/
noncomputable def monicDegreeAffineProgressionEquiv {M a : F[X]} (hM : M.Monic) {d : ℕ}
    (ha : a.degree < (M.natDegree + d : ℕ)) :
    MonicDegree F d ≃ {f : MonicDegree F (M.natDegree + d) // M ∣ (f : F[X]) - a} := by
  let φ : MonicDegree F d → {f : MonicDegree F (M.natDegree + d) // M ∣ (f : F[X]) - a} :=
    fun g ↦ ⟨⟨a + g.val * M, monicDegree_affine hM ha g⟩,
      by simpa only [add_sub_cancel_left] using (dvd_mul_left M g.val)⟩
  apply Equiv.ofBijective φ
  constructor
  · intro g h hgh
    have he := congrArg (fun f : {f : MonicDegree F (M.natDegree + d) // M ∣ (f : F[X]) - a} ↦
      f.val.val) hgh
    change a + g.val * M = a + h.val * M at he
    exact Subtype.ext (mul_right_cancel₀ hM.ne_zero (add_left_cancel he))
  · intro f
    obtain ⟨g, hg⟩ := f.property
    have hlt : a.degree < f.val.val.degree := by
      rw [degree_eq_natDegree f.val.property.1.ne_zero, f.val.property.2]
      exact ha
    have hmon : g.Monic := hM.of_mul_monic_left (by rw [← hg]; exact f.val.property.1.sub_of_left hlt)
    have hdeg : g.natDegree = d := by
      have hdiff : (f.val.val - a).natDegree = M.natDegree + d := by
        rw [sub_eq_add_neg, natDegree_add_eq_left_of_degree_lt (by simpa only [degree_neg] using hlt),
          f.val.property.2]
      rw [hg, natDegree_mul hM.ne_zero hmon.ne_zero] at hdiff
      omega
    refine ⟨⟨g, hmon, hdeg⟩, Subtype.ext (Subtype.ext ?_)⟩
    change a + g * M = f.val.val
    rw [mul_comm, ← hg]
    ring

@[simp] theorem monicDegreeAffineProgressionEquiv_apply {M a : F[X]} (hM : M.Monic) {d : ℕ}
    (ha : a.degree < (M.natDegree + d : ℕ)) (g : MonicDegree F d) :
    ((monicDegreeAffineProgressionEquiv hM ha g).val : F[X]) = a + g.val * M := rfl

private theorem tsum_ite_eq_tsum_predicate {ι : Type*} [Finite ι] (p : ι → Prop) (w : ι → ℝ) :
    (∑' x : ι, if p x then w x else 0) = ∑' x : {x : ι // p x}, w x.val := by
  let := Fintype.ofFinite ι
  simp only [tsum_fintype]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype (Finset.univ.filter p) (by simp) w

/-- Weighted affine sums equal indicator-restricted sums in the larger monic stratum. -/
theorem tsum_monicDegree_affine_eq_congruence [Finite F] {M a : F[X]} (hM : M.Monic) {d : ℕ}
    (ha : a.degree < (M.natDegree + d : ℕ)) (w : F[X] → ℝ) :
    (∑' g : MonicDegree F d, w (a + g.val * M)) =
      ∑' f : MonicDegree F (M.natDegree + d), if M ∣ f.val - a then w f.val else 0 := by
  calc
    _ = ∑' f : {f : MonicDegree F (M.natDegree + d) // M ∣ f.val - a}, w f.val.val := by
      simpa only [monicDegreeAffineProgressionEquiv_apply] using
        (monicDegreeAffineProgressionEquiv hM ha).tsum_eq (fun f ↦ w f.val.val)
    _ = _ := by
      exact (tsum_ite_eq_tsum_predicate
        (fun f : MonicDegree F (M.natDegree + d) ↦ M ∣ f.val - a) (fun f ↦ w f.val)).symm

variable [Finite F]

/-- The von Mangoldt divisor identity with an arbitrary real polynomial weight. -/
theorem tsum_monicDegree_vonMangoldt_weight (N : ℕ) (w : F[X] → ℝ) :
    (∑' f : MonicDegree F N, (vonMangoldt f.val : ℝ) * w f.val) =
      -∑ k ∈ Finset.range (N + 1), (k : ℝ) *
        ∑' A : MonicDegree F k, (moebius A.val : ℝ) *
          ∑' B : MonicDegree F (N - k), w (A.val * B.val) := by
  let : ∀ n : ℕ, Fintype (MonicDegree F n) := fun n ↦ Fintype.ofFinite _
  have hΛ (f : MonicDegree F N) := vonMangoldt_eq_neg_tsum_moebius_mul_natDegree_real f.property.1
  calc
    _ = -∑' f : MonicDegree F N, ∑' A : monicDivisors f.val,
        (moebius (A : F[X]) : ℝ) * ((A : F[X]).natDegree : ℝ) * w f.val := by
      simp_rw [hΛ, neg_mul, tsum_mul_right, tsum_neg]
    _ = -∑ k ∈ Finset.range (N + 1), ∑' A : MonicDegree F k,
        ∑' B : MonicDegree F (N - k), (moebius A.val : ℝ) * (A.val.natDegree : ℝ) *
          w (B.val * A.val) := by
      rw [tsum_monicDegree_divisors_weighted N
        (fun f A : F[X] ↦ (moebius A : ℝ) * (A.natDegree : ℝ) * w f)]
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      simp only [tsum_fintype, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro A hA
      apply Finset.sum_congr rfl
      intro B hB
      rw [A.property.2, mul_comm B.val A.val]
      ring

/-- The real indicator sum is the natural complementary-factor count. -/
theorem tsum_primeProgressionFactor_indicator (M a A : F[X]) (n : ℕ) :
    (∑' B : MonicDegree F n, if M ∣ A * B.val - a then (1 : ℝ) else 0) =
      (primeProgressionFactorCount M a A n : ℝ) := by
  calc
    _ = ∑' B : {B : MonicDegree F n // M ∣ A * B.val - a}, (1 : ℝ) := by
      exact tsum_ite_eq_tsum_predicate
        (fun B : MonicDegree F n ↦ M ∣ A * B.val - a) (fun _ ↦ (1 : ℝ))
    _ = _ := by rw [tsum_const, nsmul_eq_mul, mul_one]; rfl

/-- The von Mangoldt sum in a monic affine progression. -/
noncomputable def primeProgressionVonMangoldtSum (M a : F[X]) (d : ℕ) : ℝ :=
  ∑' g : MonicDegree F d, (vonMangoldt (a + g.val * M) : ℝ)

/-- The exact contribution of divisors of one degree. -/
noncomputable def primeProgressionDivisorDegreeTerm (M a : F[X]) (d k : ℕ) : ℝ :=
  (k : ℝ) * ∑' A : MonicDegree F k,
    (moebius A.val : ℝ) * (primeProgressionFactorCount M a A.val (M.natDegree + d - k) : ℝ)

/-- Equation 5.9: exact factor-pair congruence decomposition of a prime progression. -/
theorem primeProgressionVonMangoldtSum_eq_divisor_sum {M a : F[X]} (hM : M.Monic) {d : ℕ}
    (ha : a.degree < (M.natDegree + d : ℕ)) :
    primeProgressionVonMangoldtSum M a d =
      -∑ k ∈ Finset.range (M.natDegree + d + 1), primeProgressionDivisorDegreeTerm M a d k := by
  rw [primeProgressionVonMangoldtSum, tsum_monicDegree_affine_eq_congruence hM ha (fun f : F[X] ↦ (vonMangoldt f : ℝ))]
  have hweight (f : MonicDegree F (M.natDegree + d)) :
      (if M ∣ f.val - a then (vonMangoldt f.val : ℝ) else 0) =
      (vonMangoldt f.val : ℝ) * (if M ∣ f.val - a then (1 : ℝ) else 0) := by split_ifs <;> simp
  simp_rw [hweight]
  rw [tsum_monicDegree_vonMangoldt_weight (M.natDegree + d)
    (fun f : F[X] ↦ if M ∣ f - a then (1 : ℝ) else 0)]
  simp only [primeProgressionDivisorDegreeTerm, tsum_primeProgressionFactor_indicator]

omit [Finite F] in
/-- Coprimality of every contributing factor can be imposed exactly in Equation 5.9. -/
theorem primeProgressionDivisorDegreeTerm_eq_coprime {M a : F[X]} (ha : IsCoprime a M) (d k : ℕ) :
    primeProgressionDivisorDegreeTerm M a d k =
      (k : ℝ) * ∑' A : MonicDegree F k,
        if IsCoprime A.val M then (moebius A.val : ℝ) *
          (primeProgressionFactorCount M a A.val (M.natDegree + d - k) : ℝ) else 0 := by
  unfold primeProgressionDivisorDegreeTerm
  congr 1
  apply tsum_congr
  intro A
  split_ifs with hc
  · rfl
  · rw [primeProgressionFactorCount_of_not_coprime ha hc]
    simp

/-- In the small-divisor range the degree term is exactly the normalized Möbius coefficient. -/
theorem primeProgressionDivisorDegreeTerm_small {M a : F[X]} (hM : M.Monic)
    (ha : IsCoprime a M) {d k : ℕ} (hk : k ≤ d) :
    primeProgressionDivisorDegreeTerm M a d k =
      (Nat.card F : ℝ) ^ d * ((k : ℝ) * rawPrimeProgressionCoefficient M k) := by
  let : Fintype (MonicDegree F k) := Fintype.ofFinite _
  have hq : (Nat.card F : ℝ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := F)).ne'
  simp only [primeProgressionDivisorDegreeTerm, rawPrimeProgressionCoefficient, tsum_fintype,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro A hA
  rw [primeProgressionFactorCount_small hM ha hk]
  simp only [coprimeMobiusNormWeight, A.property.2]
  split_ifs <;> simp only [Nat.cast_pow, Nat.cast_zero, mul_zero]
  rw [pow_sub₀ _ hq hk]
  ring

/-- Exact small-divisor main term and unestimated large-divisor remainder. -/
theorem primeProgressionVonMangoldtSum_eq_small_large {M a : F[X]} (hM : M.Monic)
    (ha : IsCoprime a M) {d : ℕ} (hadeg : a.degree < (M.natDegree + d : ℕ)) :
    primeProgressionVonMangoldtSum M a d =
      -(Nat.card F : ℝ) ^ d *
        (∑ k ∈ Finset.range (d + 1), (k : ℝ) * rawPrimeProgressionCoefficient M k) -
      ∑ k ∈ Finset.Ico (d + 1) (M.natDegree + d + 1), primeProgressionDivisorDegreeTerm M a d k := by
  have hs : (∑ k ∈ Finset.range (d + 1), primeProgressionDivisorDegreeTerm M a d k) =
      (Nat.card F : ℝ) ^ d *
        (∑ k ∈ Finset.range (d + 1), (k : ℝ) * rawPrimeProgressionCoefficient M k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    exact primeProgressionDivisorDegreeTerm_small hM ha (by simpa using Finset.mem_range.mp hk)
  rw [primeProgressionVonMangoldtSum_eq_divisor_sum hM hadeg,
    ← Finset.sum_range_add_sum_Ico (primeProgressionDivisorDegreeTerm M a d)
      (show d + 1 ≤ M.natDegree + d + 1 by omega), hs]
  ring

/-- The large-divisor remainder in a prime progression, with no estimate imposed. -/
noncomputable def primeProgressionLargeDivisorTerm (M a : F[X]) (d : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ico (d + 1) (M.natDegree + d + 1), primeProgressionDivisorDegreeTerm M a d k

/-- The small-divisor error after subtracting the reciprocal-totient main term. -/
noncomputable def primeProgressionSmallDivisorError (M : F[X]) (d : ℕ) : ℝ :=
  -(Nat.card F : ℝ) ^ d *
    ((∑ k ∈ Finset.range (d + 1), (k : ℝ) * rawPrimeProgressionCoefficient M k) +
      (Nat.card F : ℝ) ^ M.natDegree / (polynomialTotient M : ℝ))

/-- Exact main term, small-divisor error, and large-divisor remainder. -/
theorem primeProgressionVonMangoldtSum_eq_main_error_large {M a : F[X]} (hM : M.Monic)
    (ha : IsCoprime a M) {d : ℕ} (hadeg : a.degree < (M.natDegree + d : ℕ)) :
    primeProgressionVonMangoldtSum M a d =
      (Nat.card F : ℝ) ^ (M.natDegree + d) / (polynomialTotient M : ℝ) +
        primeProgressionSmallDivisorError M d - primeProgressionLargeDivisorTerm M a d := by
  rw [primeProgressionVonMangoldtSum_eq_small_large hM ha hadeg]
  simp only [primeProgressionSmallDivisorError, primeProgressionLargeDivisorTerm, pow_add]
  ring

/-- Proposition 5.2 gives a uniform subexponential bound for the entire small-divisor error. -/
theorem primeProgressionSmallDivisorError_bound (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : F[X], M.Monic → Squarefree M → ∀ d : ℕ,
      ‖primeProgressionSmallDivisorError M d‖ ≤
        C * (Nat.card F : ℝ) ^ (η * ((M.natDegree : ℝ) + d)) := by
  obtain ⟨C, hC, hb⟩ := primeProgressionCoefficient_error_bound (F := F) η hη
  refine ⟨C, hC, fun M hM hMs d ↦ ?_⟩
  have hq : (0 : ℝ) < Nat.card F := by exact_mod_cast (Nat.card_pos (α := F))
  rw [primeProgressionSmallDivisorError, norm_mul, norm_neg,
    Real.norm_of_nonneg (pow_nonneg hq.le _)]
  calc
    _ ≤ (Nat.card F : ℝ) ^ d *
        (C * (Nat.card F : ℝ) ^ (η * ((M.natDegree : ℝ) + d) - d)) :=
      mul_le_mul_of_nonneg_left (hb M hM hMs d) (pow_nonneg hq.le _)
    _ = _ := by
      rw [← Real.rpow_natCast, mul_left_comm, ← Real.rpow_add hq]
      congr 2
      ring

end ChowlaAndTwinPrimeOverFqT
