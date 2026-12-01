import Mathlib
import LeanEval.Chowla.ChowlaDraft.ExponentialSaving
import LeanEval.Chowla.ChowlaDraft.MobiusBounds
import LeanEval.Chowla.ChowlaDraft.PrimeWeightedHyperbola

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Bounds for the prime-weighted hyperbola decomposition

Estimates the small and large blocks of the hyperbola decomposition and combines them into a bound for the prime-weighted sum, including absorption of polynomial factors.
-/

section

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial UniqueFactorizationMonoid Filter Asymptotics
open scoped Polynomial BigOperators Classical
variable {F : Type*} [Field F] [Finite F]

/-- Summing one uniform degree-wise bound cancels its reciprocal cardinality factor. -/
theorem norm_tsum_monicDegree_le_rpow {b n : ℕ} {K δ : ℝ}
    (f : MonicDegree F b → ℝ)
    (hf : ∀ B, ‖f B‖ ≤ K*(Nat.card F : ℝ)^((n : ℝ)-b-δ*n)) :
    ‖∑' B, f B‖ ≤ K*(Nat.card F : ℝ)^((1-δ)*(n : ℝ)) := by
  let : Fintype (MonicDegree F b) := Fintype.ofFinite _
  have hq : (0 : ℝ)< Nat.card F := by
    exact_mod_cast (Nat.card_pos (α := F))
  calc
    _ ≤ ∑ B : MonicDegree F b, ‖f B‖ := by rw [tsum_fintype]; exact norm_sum_le _ _
    _ ≤ ∑ _B : MonicDegree F b, K*(Nat.card F : ℝ)^((n : ℝ)-b-δ*n) :=
      Finset.sum_le_sum (fun B _ => hf B)
    _ = K*(Nat.card F : ℝ)^((1-δ)*(n : ℝ)) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Nat.card_eq_fintype_card, card_monic_natDegree, Nat.cast_pow,
        ← Real.rpow_natCast (Nat.card F : ℝ) b]
      rw [mul_left_comm, ← Real.rpow_add hq]
      congr 2
      ring

/-- The single-Möbius congruence estimate controls the small-factor block. -/
theorem norm_primeWeightedSmallBlock_le {M a : F[X]} {n b : ℕ} {K δ : ℝ}
    (hf : ∀ B : MonicDegree F b,
      ‖∑' f : MonicDegree F n, if B.val ∣ a+f.val*M then (moebius f.val : ℝ) else 0‖ ≤
        K*(Nat.card F : ℝ)^((n : ℝ)-b-δ*n)) :
    ‖primeWeightedSmallBlock M a (fun f => (moebius f : ℝ)) n b‖ ≤
      K*(Nat.card F : ℝ)^((1-δ)*(n : ℝ)) := by
  apply norm_tsum_monicDegree_le_rpow
  intro B
  rw [norm_mul]
  have hμ : ‖(moebius B.val : ℝ)‖≤1 := by
    simpa only [Int.norm_cast_real] using Submission.ChowlaAndTwinPrimeOverFqT.norm_moebius_le_one B.val
  exact (mul_le_mul_of_nonneg_right hμ (norm_nonneg _)).trans (by simpa using hf B)

/-- The paired-Möbius congruence estimate controls the complementary-factor block. -/
theorem norm_primeWeightedLargeBlock_le {M a : F[X]} {n b : ℕ} {K δ : ℝ}
    (hf : ∀ B : MonicDegree F b,
      ‖∑' f : MonicDegree F n, if B.val ∣ a+f.val*M then
        (moebius ((a+f.val*M)/B.val) : ℝ)*(moebius f.val : ℝ) else 0‖ ≤
        K*(Nat.card F : ℝ)^((n : ℝ)-b-δ*n)) :
    ‖primeWeightedLargeBlock M a (fun f => (moebius f : ℝ)) n b‖ ≤
      K*(Nat.card F : ℝ)^((1-δ)*(n : ℝ)) :=
  norm_tsum_monicDegree_le_rpow _ hf

/-- An arbitrary-cutoff hyperbola sum is controlled by its two block estimates. -/
theorem norm_primeWeighted_hyperbola_le {M a : F[X]} (hM : M.Monic) {n z : ℕ}
    (ha : a.degree < (M.natDegree+n : ℕ)) (hz : z≤ M.natDegree+n)
    {E : ℝ} (hE : 0≤ E) (w : F[X] → ℝ)
    (hs : ∀ b≤ z, ‖primeWeightedSmallBlock M a w n b‖≤ E)
    (hl : ∀ c< M.natDegree+n-z, ‖primeWeightedLargeBlock M a w n c‖≤ E) :
    ‖∑' f : MonicDegree F n, (vonMangoldt (a+f.val*M) : ℝ)*w f.val‖ ≤
      2*((M.natDegree+n+1 : ℕ) : ℝ)^2*E := by
  rw [primeWeighted_hyperbola hM ha w hz]
  have hsmall :
      ‖∑ b ∈ Finset.range (z+1), ((M.natDegree+n-b : ℕ) : ℝ)*primeWeightedSmallBlock M a w n b‖ ≤
        ((z+1 : ℕ) : ℝ)*((M.natDegree+n+1 : ℕ) : ℝ)*E := by
    calc
      _ ≤ ∑ b ∈ Finset.range (z+1), ‖((M.natDegree+n-b : ℕ) : ℝ)*primeWeightedSmallBlock M a w n b‖ := norm_sum_le _ _
      _ ≤ ∑ _b ∈ Finset.range (z+1), ((M.natDegree+n+1 : ℕ) : ℝ)*E := by
        apply Finset.sum_le_sum
        intro b hb
        rw [norm_mul, Real.norm_natCast]
        apply mul_le_mul
        · exact_mod_cast (show M.natDegree+n-b≤ M.natDegree+n+1 by omega)
        · exact hs b (by have := Finset.mem_range.mp hb; omega)
        · exact norm_nonneg _
        · positivity
      _ = _ := by simp [mul_assoc]
  have hlarge :
      ‖∑ c ∈ Finset.range (M.natDegree+n-z), (c : ℝ)*primeWeightedLargeBlock M a w n c‖ ≤
        ((M.natDegree+n-z : ℕ) : ℝ)*((M.natDegree+n+1 : ℕ) : ℝ)*E := by
    calc
      _ ≤ ∑ c ∈ Finset.range (M.natDegree+n-z), ‖(c : ℝ)*primeWeightedLargeBlock M a w n c‖ := norm_sum_le _ _
      _ ≤ ∑ _c ∈ Finset.range (M.natDegree+n-z), ((M.natDegree+n+1 : ℕ) : ℝ)*E := by
        apply Finset.sum_le_sum
        intro c hc
        rw [norm_mul, Real.norm_natCast]
        apply mul_le_mul
        · exact_mod_cast (show c≤ M.natDegree+n+1 by have := Finset.mem_range.mp hc; omega)
        · exact hl c (Finset.mem_range.mp hc)
        · exact norm_nonneg _
        · positivity
      _ = _ := by simp [mul_assoc]
  have hzR : ((z+1 : ℕ) : ℝ)≤((M.natDegree+n+1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hz 1
  have hcR : ((M.natDegree+n-z : ℕ) : ℝ)≤((M.natDegree+n+1 : ℕ) : ℝ) := by exact_mod_cast (show M.natDegree+n-z≤ M.natDegree+n+1 by omega)
  have hpos : 0≤((M.natDegree+n+1 : ℕ) : ℝ)*E := mul_nonneg (Nat.cast_nonneg _) hE
  have hs' := mul_le_mul_of_nonneg_right hzR hpos
  have hl' := mul_le_mul_of_nonneg_right hcR hpos
  have hn := (norm_add_le _ _).trans (add_le_add hsmall hlarge)
  nlinarith

/-- Both halves at the midpoint require only divisors of degree at most half the total. -/
theorem norm_primeWeighted_half_hyperbola_le {M a : F[X]} (hM : M.Monic) {n : ℕ}
    (ha : a.degree < (M.natDegree+n : ℕ)) {K δ : ℝ} (hK : 0≤ K)
    (hs : ∀ b : ℕ, 2*b≤ M.natDegree+n → ∀ B : MonicDegree F b,
      ‖∑' f : MonicDegree F n, if B.val ∣ a+f.val*M then (moebius f.val : ℝ) else 0‖ ≤
        K*(Nat.card F : ℝ)^((n : ℝ)-b-δ*n))
    (hl : ∀ b : ℕ, 2*b≤ M.natDegree+n → ∀ B : MonicDegree F b,
      ‖∑' f : MonicDegree F n, if B.val ∣ a+f.val*M then
        (moebius ((a+f.val*M)/B.val) : ℝ)*(moebius f.val : ℝ) else 0‖ ≤
        K*(Nat.card F : ℝ)^((n : ℝ)-b-δ*n)) :
    ‖∑' f : MonicDegree F n, (vonMangoldt (a+f.val*M) : ℝ)*(moebius f.val : ℝ)‖ ≤
      2*((M.natDegree+n+1 : ℕ) : ℝ)^2*(K*(Nat.card F : ℝ)^((1-δ)*(n : ℝ))) := by
  apply norm_primeWeighted_hyperbola_le hM ha (z := (M.natDegree+n)/2)
    (Nat.div_le_self _ _) (mul_nonneg hK (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (fun f => (moebius f : ℝ))
  · intro b hb
    exact norm_primeWeightedSmallBlock_le (hs b (by omega))
  · intro c hc
    exact norm_primeWeightedLargeBlock_le (hl c (by omega))

/-- Uniform polynomial degree losses are absorbed while halving a positive saving. -/
theorem eventually_primeWeighted_polynomial_absorption {q δ K : ℝ}
    (hq : 1< q) (hδ : 0<δ) (hK : 0≤ K) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀≤ n → ∀ m : ℕ, m≤ n →
      2*((m+n+1 : ℕ) : ℝ)^2*(K*q^((1-δ)*(n : ℝ))) ≤
        (18*K)*q^((1-δ/2)*(n : ℝ)) := by
  have he := (isLittleO_nat_pow_mul_rpow hq (by linarith : 1-δ<1-δ/2) 2).bound
    (by norm_num : (0 : ℝ)<1)
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp he
  refine ⟨max n₀ 1,fun n hn m hm => ?_⟩
  have hn1 : 1≤ n := le_trans (le_max_right _ _) hn
  have hnR : (1 : ℝ)≤ n := by exact_mod_cast hn1
  have hmR : (m : ℝ)≤ n := by exact_mod_cast hm
  have hq0 : 0≤ q := (zero_lt_one.trans hq).le
  have hg := hn₀ n (le_trans (le_max_left _ _) hn)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hq0 _)),
    Real.norm_of_nonneg (Real.rpow_nonneg hq0 _), one_mul] at hg
  have hmn : ((m+n+1 : ℕ) : ℝ)^2≤9*(n : ℝ)^2 := by
    push_cast
    nlinarith [sq_nonneg ((m : ℝ)+(n : ℝ)+1-3*n)]
  calc
    _ ≤ 18*K*((n : ℝ)^2*q^((1-δ)*(n : ℝ))) := by
      have hh := mul_le_mul_of_nonneg_right hmn (mul_nonneg hK (Real.rpow_nonneg hq0 ((1-δ)*(n : ℝ))))
      nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hg (by positivity)

end ChowlaAndTwinPrimeOverFqT
