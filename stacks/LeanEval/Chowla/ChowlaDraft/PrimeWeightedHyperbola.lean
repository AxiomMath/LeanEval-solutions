import Mathlib
import LeanEval.Chowla.ChowlaDraft.PrimeProgressionDivisorSplit

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Hyperbola method for prime-weighted sums

Rewrites prime-weighted sums over monic polynomials as sums over factor and complement degrees, giving the hyperbola decomposition at a cutoff.
-/

section

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial UniqueFactorizationMonoid
open scoped Polynomial BigOperators Classical

variable {F : Type*} [Field F]

private theorem primeWeighted_mul_div_cancel (g : F[X]) {M : F[X]} (hM : M ≠ 0) :
    g * M / M = g := by
  apply (EuclideanDomain.div_eq_iff_eq_mul_of_dvd _ _ _ hM (dvd_mul_left M g)).mpr
  ring

variable [Finite F]

/-- The complementary-degree von Mangoldt convolution with an arbitrary real weight. -/
theorem tsum_monicDegree_vonMangoldt_complement_weight (N : ℕ) (w : F[X] → ℝ) :
    (∑' f : MonicDegree F N, (vonMangoldt f.val : ℝ) * w f.val) =
      ∑ b ∈ Finset.range (N + 1), ((N - b : ℕ) : ℝ) *
        ∑' B : MonicDegree F b, (moebius B.val : ℝ) *
          ∑' C : MonicDegree F (N - b), w (B.val * C.val) := by
  let : ∀ n : ℕ, Fintype (MonicDegree F n) := fun n ↦ Fintype.ofFinite _
  have hΛ (f : MonicDegree F N) : (vonMangoldt f.val : ℝ) =
      ∑' B : monicDivisors f.val, (moebius (B : F[X]) : ℝ) *
        ((f.val / (B : F[X])).natDegree : ℝ) := by
    let : Fintype (monicDivisors f.val) := (finite_monicDivisors f.property.1.ne_zero).fintype
    have h := congrArg (fun z : ℤ ↦ (z : ℝ)) (vonMangoldt_eq_tsum_moebius_mul_natDegree_div f.property.1)
    simpa only [tsum_fintype, Int.cast_natCast, Int.cast_sum, Int.cast_mul] using h
  calc
    _ = ∑' f : MonicDegree F N, ∑' B : monicDivisors f.val,
        (moebius (B : F[X]) : ℝ) * ((f.val / (B : F[X])).natDegree : ℝ) * w f.val := by
      simp_rw [hΛ, tsum_mul_right]
    _ = ∑ b ∈ Finset.range (N + 1), ∑' B : MonicDegree F b,
        ∑' C : MonicDegree F (N - b), (moebius B.val : ℝ) *
          ((C.val * B.val / B.val).natDegree : ℝ) * w (C.val * B.val) := by
      rw [tsum_monicDegree_divisors_weighted N
        (fun f B : F[X] ↦ (moebius B : ℝ) * ((f / B).natDegree : ℝ) * w f)]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b hb
      simp only [tsum_fintype, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro B hB
      apply Finset.sum_congr rfl
      intro C hC
      rw [primeWeighted_mul_div_cancel C.val B.property.1.ne_zero, C.property.2,
        mul_comm C.val B.val]
      ring

/-- The weight transported from affine quotients to the ambient polynomial stratum. -/
noncomputable def primeWeightedAmbientWeight (M a : F[X]) (w : F[X] → ℝ) (f : F[X]) : ℝ :=
  if M ∣ f - a then w ((f - a) / M) else 0

/-- Transport an arbitrary prime-weighted affine sum to the full monic stratum. -/
theorem primeWeighted_sum_eq_ambient {M a : F[X]} (hM : M.Monic) {d : ℕ}
    (ha : a.degree < (M.natDegree + d : ℕ)) (w : F[X] → ℝ) :
    (∑' g : MonicDegree F d, (vonMangoldt (a + g.val * M) : ℝ) * w g.val) =
      ∑' f : MonicDegree F (M.natDegree + d),
        (vonMangoldt f.val : ℝ) * primeWeightedAmbientWeight M a w f.val := by
  have he := tsum_monicDegree_affine_eq_congruence hM ha
    (fun f : F[X] ↦ (vonMangoldt f : ℝ) * w ((f - a) / M))
  simp only [add_sub_cancel_left, primeWeighted_mul_div_cancel _ hM.ne_zero] at he
  rw [he]
  apply tsum_congr
  intro f
  unfold primeWeightedAmbientWeight
  split_ifs <;> simp

/-- One degree of the Möbius factor in the weighted factor-pair convolution. -/
noncomputable def primeWeightedFactorDegree (M a : F[X]) (w : F[X] → ℝ) (N b : ℕ) : ℝ :=
  ((N - b : ℕ) : ℝ) * ∑' B : MonicDegree F b, (moebius B.val : ℝ) *
    ∑' C : MonicDegree F (N - b), primeWeightedAmbientWeight M a w (B.val * C.val)

/-- One degree of the complementary factor, with the factor sums exchanged. -/
noncomputable def primeWeightedComplementDegree (M a : F[X]) (w : F[X] → ℝ) (N c : ℕ) : ℝ :=
  (c : ℝ) * ∑' C : MonicDegree F c, ∑' B : MonicDegree F (N - c),
    (moebius B.val : ℝ) * primeWeightedAmbientWeight M a w (B.val * C.val)

/-- The full weighted affine sum is its exact factor-pair convolution. -/
theorem primeWeighted_sum_eq_factor_sum {M a : F[X]} (hM : M.Monic) {d : ℕ}
    (ha : a.degree < (M.natDegree + d : ℕ)) (w : F[X] → ℝ) :
    (∑' g : MonicDegree F d, (vonMangoldt (a + g.val * M) : ℝ) * w g.val) =
      ∑ b ∈ Finset.range (M.natDegree + d + 1), primeWeightedFactorDegree M a w (M.natDegree + d) b := by
  rw [primeWeighted_sum_eq_ambient hM ha w, tsum_monicDegree_vonMangoldt_complement_weight]
  rfl

/-- Exchanging factors reflects the degree around the total degree. -/
theorem primeWeightedFactorDegree_eq_complement (M a : F[X]) (w : F[X] → ℝ)
    {N b : ℕ} (hb : b ≤ N) :
    primeWeightedFactorDegree M a w N b = primeWeightedComplementDegree M a w N (N - b) := by
  let : ∀ n : ℕ, Fintype (MonicDegree F n) := fun n ↦ Fintype.ofFinite _
  unfold primeWeightedFactorDegree primeWeightedComplementDegree
  rw [Nat.sub_sub_self hb]
  simp only [tsum_fintype, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- The large-factor range is exactly the short complementary-factor range. -/
theorem sum_large_primeWeightedFactorDegree (M a : F[X]) (w : F[X] → ℝ)
    {N z : ℕ} (hz : z ≤ N) :
    (∑ b ∈ Finset.Ico (z + 1) (N + 1), primeWeightedFactorDegree M a w N b) =
      ∑ c ∈ Finset.range (N - z), primeWeightedComplementDegree M a w N c := by
  apply Finset.sum_bij (fun b _ ↦ N - b)
  · intro b hb
    have hb' := Finset.mem_Ico.mp hb
    apply Finset.mem_range.mpr
    omega
  · intro b hb c hc hbc
    have hb' := Finset.mem_Ico.mp hb
    have hc' := Finset.mem_Ico.mp hc
    omega
  · intro c hc
    have hc' := Finset.mem_range.mp hc
    refine ⟨N - c, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro b hb
    exact primeWeightedFactorDegree_eq_complement M a w (by have := Finset.mem_Ico.mp hb; omega)

/-- Arbitrary-cutoff prime-weighted hyperbola identity in exact factor-pair form. -/
theorem primeWeighted_hyperbola_factor_pairs {M a : F[X]} (hM : M.Monic) {d : ℕ}
    (ha : a.degree < (M.natDegree + d : ℕ)) (w : F[X] → ℝ) {z : ℕ}
    (hz : z ≤ M.natDegree + d) :
    (∑' g : MonicDegree F d, (vonMangoldt (a + g.val * M) : ℝ) * w g.val) =
      (∑ b ∈ Finset.range (z + 1), primeWeightedFactorDegree M a w (M.natDegree + d) b) +
      ∑ c ∈ Finset.range (M.natDegree + d - z), primeWeightedComplementDegree M a w (M.natDegree + d) c := by
  rw [primeWeighted_sum_eq_factor_sum hM ha w,
    ← Finset.sum_range_add_sum_Ico (primeWeightedFactorDegree M a w (M.natDegree + d))
      (Nat.add_le_add_right hz 1), sum_large_primeWeightedFactorDegree M a w hz]

/-- A divisor in the affine progression can instead be fixed as one member of a factor pair. -/
theorem tsum_affine_divisor_eq_factor_congruence {M a D : F[X]} (hM : M.Monic) (hD : D.Monic)
    {d : ℕ} (ha : a.degree < (M.natDegree + d : ℕ)) (hDN : D.natDegree ≤ M.natDegree + d)
    (u : F[X] → ℝ) :
    (∑' C : MonicDegree F (M.natDegree + d - D.natDegree),
      if M ∣ D * C.val - a then u (D * C.val) else 0) =
      ∑' g : MonicDegree F d, if D ∣ a + g.val * M then u (a + g.val * M) else 0 := by
  have hDsum := tsum_monicDegree_affine_eq_congruence (a := (0 : F[X])) hD
    (d := M.natDegree + d - D.natDegree) (by simp)
    (fun f : F[X] ↦ if M ∣ f - a then u f else 0)
  rw [Nat.add_sub_of_le hDN] at hDsum
  simp only [zero_add, sub_zero] at hDsum
  have hMsum := tsum_monicDegree_affine_eq_congruence hM ha
    (fun f : F[X] ↦ if D ∣ f then u f else 0)
  calc
    _ = ∑' f : MonicDegree F (M.natDegree + d),
        if D ∣ f.val then (if M ∣ f.val - a then u f.val else 0) else 0 := by
      simpa only [mul_comm] using hDsum
    _ = ∑' f : MonicDegree F (M.natDegree + d),
        if M ∣ f.val - a then (if D ∣ f.val then u f.val else 0) else 0 := by
      apply tsum_congr
      intro f
      split_ifs <;> rfl
    _ = _ := hMsum.symm

/-- The raw small-divisor hyperbola block, before its degree multiplier. -/
noncomputable def primeWeightedSmallBlock (M a : F[X]) (w : F[X] → ℝ) (d b : ℕ) : ℝ :=
  ∑' B : MonicDegree F b, (moebius B.val : ℝ) *
    ∑' g : MonicDegree F d, if B.val ∣ a + g.val * M then w g.val else 0

/-- The raw complementary-divisor block, before its degree multiplier. -/
noncomputable def primeWeightedLargeBlock (M a : F[X]) (w : F[X] → ℝ) (d c : ℕ) : ℝ :=
  ∑' C : MonicDegree F c, ∑' g : MonicDegree F d,
    if C.val ∣ a + g.val * M then (moebius ((a + g.val * M) / C.val) : ℝ) * w g.val else 0

/-- Fixed small factors give exactly the corresponding affine divisibility sums. -/
theorem primeWeighted_factor_core_eq_small {M a : F[X]} (hM : M.Monic) {d b : ℕ}
    (ha : a.degree < (M.natDegree + d : ℕ)) (hb : b ≤ M.natDegree + d) (w : F[X] → ℝ) :
    (∑' B : MonicDegree F b, (moebius B.val : ℝ) *
      ∑' C : MonicDegree F (M.natDegree + d - b), primeWeightedAmbientWeight M a w (B.val * C.val)) =
        primeWeightedSmallBlock M a w d b := by
  unfold primeWeightedSmallBlock
  apply tsum_congr
  intro B
  congr 1
  have he := tsum_affine_divisor_eq_factor_congruence hM B.property.1 ha
    (by simpa only [B.property.2] using hb) (fun f : F[X] ↦ w ((f - a) / M))
  rw [B.property.2] at he
  simpa only [primeWeightedAmbientWeight, add_sub_cancel_left,
    primeWeighted_mul_div_cancel _ hM.ne_zero] using he

/-- Fixed complementary factors give the quotient-Möbius affine divisibility sums. -/
theorem primeWeighted_complement_core_eq_large {M a : F[X]} (hM : M.Monic) {d c : ℕ}
    (ha : a.degree < (M.natDegree + d : ℕ)) (hc : c ≤ M.natDegree + d) (w : F[X] → ℝ) :
    (∑' C : MonicDegree F c, ∑' B : MonicDegree F (M.natDegree + d - c),
      (moebius B.val : ℝ) * primeWeightedAmbientWeight M a w (B.val * C.val)) =
        primeWeightedLargeBlock M a w d c := by
  unfold primeWeightedLargeBlock
  apply tsum_congr
  intro C
  have he := tsum_affine_divisor_eq_factor_congruence hM C.property.1 ha
    (by simpa only [C.property.2] using hc)
    (fun f : F[X] ↦ (moebius (f / C.val) : ℝ) * w ((f - a) / M))
  rw [C.property.2] at he
  have hterm (B : MonicDegree F (M.natDegree + d - c)) :
      (if M ∣ C.val * B.val - a then
        (moebius (C.val * B.val / C.val) : ℝ) * w ((C.val * B.val - a) / M) else 0) =
      (moebius B.val : ℝ) * primeWeightedAmbientWeight M a w (B.val * C.val) := by
    rw [mul_comm C.val B.val, primeWeighted_mul_div_cancel _ C.property.1.ne_zero]
    unfold primeWeightedAmbientWeight
    split_ifs <;> simp
  simp_rw [hterm] at he
  simpa only [add_sub_cancel_left, primeWeighted_mul_div_cancel _ hM.ne_zero] using he

/-- Small-factor and complementary-factor blocks coincide under degree reflection. -/
theorem primeWeightedSmallBlock_eq_largeComplement {M a : F[X]} (hM : M.Monic) {d b : ℕ}
    (ha : a.degree < (M.natDegree + d : ℕ)) (hb : b ≤ M.natDegree + d) (w : F[X] → ℝ) :
    primeWeightedSmallBlock M a w d b = primeWeightedLargeBlock M a w d (M.natDegree + d - b) := by
  let : ∀ n : ℕ, Fintype (MonicDegree F n) := fun n ↦ Fintype.ofFinite _
  rw [← primeWeighted_factor_core_eq_small hM ha hb w,
    ← primeWeighted_complement_core_eq_large hM ha (Nat.sub_le _ _) w,
    Nat.sub_sub_self hb]
  simp only [tsum_fintype, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- The positive complementary-degree hyperbola identity, with arbitrary real quotient weight. -/
theorem primeWeighted_hyperbola {M a : F[X]} (hM : M.Monic) {d : ℕ}
    (ha : a.degree < (M.natDegree + d : ℕ)) (w : F[X] → ℝ) {z : ℕ}
    (hz : z ≤ M.natDegree + d) :
    (∑' g : MonicDegree F d, (vonMangoldt (a + g.val * M) : ℝ) * w g.val) =
      (∑ b ∈ Finset.range (z + 1), ((M.natDegree + d - b : ℕ) : ℝ) * primeWeightedSmallBlock M a w d b) +
      ∑ c ∈ Finset.range (M.natDegree + d - z), (c : ℝ) * primeWeightedLargeBlock M a w d c := by
  rw [primeWeighted_hyperbola_factor_pairs hM ha w hz]
  congr 1
  · apply Finset.sum_congr rfl
    intro b hb
    rw [primeWeightedFactorDegree, primeWeighted_factor_core_eq_small hM ha
      (by have := Finset.mem_range.mp hb; omega) w]
  · apply Finset.sum_congr rfl
    intro c hc
    rw [primeWeightedComplementDegree, primeWeighted_complement_core_eq_large hM ha
      (by have := Finset.mem_range.mp hc; omega) w]

/-- The negative divisor-degree convolution in terms of the raw small-factor blocks. -/
theorem primeWeighted_sum_eq_neg_small_blocks {M a : F[X]} (hM : M.Monic) {d : ℕ}
    (ha : a.degree < (M.natDegree + d : ℕ)) (w : F[X] → ℝ) :
    (∑' g : MonicDegree F d, (vonMangoldt (a + g.val * M) : ℝ) * w g.val) =
      -∑ b ∈ Finset.range (M.natDegree + d + 1), (b : ℝ) * primeWeightedSmallBlock M a w d b := by
  rw [primeWeighted_sum_eq_ambient hM ha w, tsum_monicDegree_vonMangoldt_weight]
  congr 1
  apply Finset.sum_congr rfl
  intro b hb
  rw [primeWeighted_factor_core_eq_small hM ha (by have := Finset.mem_range.mp hb; omega) w]

/-- The published negative-degree hyperbola form, with the same two exact finite blocks. -/
theorem primeWeighted_hyperbola_negative {M a : F[X]} (hM : M.Monic) {d : ℕ}
    (ha : a.degree < (M.natDegree + d : ℕ)) (w : F[X] → ℝ) {z : ℕ}
    (hz : z ≤ M.natDegree + d) :
    (∑' g : MonicDegree F d, (vonMangoldt (a + g.val * M) : ℝ) * w g.val) =
      -(∑ b ∈ Finset.range (z + 1), (b : ℝ) * primeWeightedSmallBlock M a w d b) -
      ∑ c ∈ Finset.range (M.natDegree + d - z),
        ((M.natDegree + d - c : ℕ) : ℝ) * primeWeightedLargeBlock M a w d c := by
  have hreflect :
      (∑ b ∈ Finset.Ico (z + 1) (M.natDegree + d + 1), (b : ℝ) * primeWeightedSmallBlock M a w d b) =
      ∑ c ∈ Finset.range (M.natDegree + d - z),
        ((M.natDegree + d - c : ℕ) : ℝ) * primeWeightedLargeBlock M a w d c := by
    apply Finset.sum_bij (fun b _ ↦ M.natDegree + d - b)
    · intro b hb
      have hb' := Finset.mem_Ico.mp hb
      apply Finset.mem_range.mpr
      omega
    · intro b hb c hc hbc
      have hb' := Finset.mem_Ico.mp hb
      have hc' := Finset.mem_Ico.mp hc
      omega
    · intro c hc
      have hc' := Finset.mem_range.mp hc
      refine ⟨M.natDegree + d - c, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro b hb
      have hbN : b ≤ M.natDegree + d := by have := Finset.mem_Ico.mp hb; omega
      rw [Nat.sub_sub_self hbN, primeWeightedSmallBlock_eq_largeComplement hM ha hbN w]
  rw [primeWeighted_sum_eq_neg_small_blocks hM ha w,
    ← Finset.sum_range_add_sum_Ico (fun b ↦ (b : ℝ) * primeWeightedSmallBlock M a w d b)
      (Nat.add_le_add_right hz 1), hreflect]
  ring

end ChowlaAndTwinPrimeOverFqT
