import Mathlib
import LeanEval.Chowla.ChowlaDraft.PrimeWeightedHyperbolaBound
import LeanEval.Chowla.ChowlaDraft.TwinDivisorAsymptotics

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

section

/-!
# Large-divisor range in the twin-prime problem

A uniform prime-weighted affine estimate yields a power saving for the large-divisor part of the twin divisor sum, with exponent depending only on the parameters and not on the shift.
-/

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial UniqueFactorizationMonoid Filter Asymptotics
open scoped Polynomial BigOperators Classical
variable {F : Type*} [Field F] [Finite F]

/-- A uniform prime-weighted bound controls one complementary degree block. -/
theorem norm_twinDivisorDegreeTerm_le {d k : ℕ} (hk : k≤ d) (h : F[X]) {K δ : ℝ}
    (hb : ∀ N : MonicDegree F (d-k),
      ‖∑' M : MonicDegree F k, (vonMangoldt (h+M.val*N.val) : ℝ)*(moebius M.val : ℝ)‖ ≤
        K*(Nat.card F : ℝ)^((1-δ)*(k : ℝ))) :
    ‖twinDivisorDegreeTerm d h k‖ ≤ (k : ℝ)*K*(Nat.card F : ℝ)^((d : ℝ)-δ*k) := by
  let : Fintype (MonicDegree F (d-k)) := Fintype.ofFinite _
  have hq : (0 : ℝ)< Nat.card F := by exact_mod_cast (Nat.card_pos (α := F))
  rw [twinDivisorDegreeTerm_eq_reordered, norm_mul, Real.norm_natCast]
  have hinner :
      ‖∑' N : MonicDegree F (d-k), ∑' M : MonicDegree F k,
        (moebius M.val : ℝ)*(vonMangoldt (h+M.val*N.val) : ℝ)‖ ≤
        K*(Nat.card F : ℝ)^((d : ℝ)-δ*k) := by
    calc
      _ ≤ ∑ N : MonicDegree F (d-k), ‖∑' M : MonicDegree F k,
          (moebius M.val : ℝ)*(vonMangoldt (h+M.val*N.val) : ℝ)‖ := by
        rw [tsum_fintype]; exact norm_sum_le _ _
      _ ≤ ∑ _N : MonicDegree F (d-k), K*(Nat.card F : ℝ)^((1-δ)*(k : ℝ)) := by
        apply Finset.sum_le_sum
        intro N _
        simpa only [mul_comm] using hb N
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [← Nat.card_eq_fintype_card, card_monic_natDegree, Nat.cast_pow,
          ← Real.rpow_natCast (Nat.card F : ℝ) (d-k), mul_left_comm, ← Real.rpow_add hq,
          Nat.cast_sub hk]
        congr 2
        ring
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg k)

/-- The large divisor interval converts a saving in the inner degree into a saving
in the total degree, uniformly in every complementary multiplier. -/
theorem norm_twinLargeDivisorTerm_le {κ δ K : ℝ} (hκ : 0≤κ) (hδ : 0≤δ) (hK : 0≤ K)
    (h : F[X]) (d : ℕ)
    (hb : ∀ k ∈ Finset.Ico (⌊κ*(d : ℝ)⌋₊+1) (d+1), ∀ N : MonicDegree F (d-k),
      ‖∑' M : MonicDegree F k, (vonMangoldt (h+M.val*N.val) : ℝ)*(moebius M.val : ℝ)‖ ≤
        K*(Nat.card F : ℝ)^((1-δ)*(k : ℝ))) :
    ‖twinLargeDivisorTerm κ h d‖ ≤
      ((d+1 : ℕ) : ℝ)^2*(K*(Nat.card F : ℝ)^((1-δ*κ)*(d : ℝ))) := by
  have hq : (1 : ℝ)≤ Nat.card F := by
    exact_mod_cast (Nat.card_pos (α := F))
  let E := K*(Nat.card F : ℝ)^((1-δ*κ)*(d : ℝ))
  have hE : 0≤ E := mul_nonneg hK (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hterm (k : ℕ) (hk : k∈Finset.Ico (⌊κ*(d : ℝ)⌋₊+1) (d+1)) :
      ‖twinDivisorDegreeTerm d h k‖≤((d+1 : ℕ) : ℝ)*E := by
    have hkd : k≤ d := by have := Finset.mem_Ico.mp hk; omega
    have hkfloor : ⌊κ*(d : ℝ)⌋₊< k := by have := Finset.mem_Ico.mp hk; omega
    have hkR : κ*(d : ℝ)< k := (Nat.floor_lt (mul_nonneg hκ (Nat.cast_nonneg d))).mp hkfloor
    have hpow : (Nat.card F : ℝ)^((d : ℝ)-δ*k)≤(Nat.card F : ℝ)^((1-δ*κ)*(d : ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_le hq
      nlinarith [mul_le_mul_of_nonneg_left hkR.le hδ]
    calc
      _ ≤ (k : ℝ)*K*(Nat.card F : ℝ)^((d : ℝ)-δ*k) := norm_twinDivisorDegreeTerm_le hkd h (hb k hk)
      _ ≤ (k : ℝ)*E := by
        dsimp [E]
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hpow (mul_nonneg (Nat.cast_nonneg k) hK)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (show k≤ d+1 by omega)) hE
  unfold twinLargeDivisorTerm
  calc
    _ ≤ ∑ k ∈ Finset.Ico (⌊κ*(d : ℝ)⌋₊+1) (d+1), ‖twinDivisorDegreeTerm d h k‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.Ico (⌊κ*(d : ℝ)⌋₊+1) (d+1), ((d+1 : ℕ) : ℝ)*E :=
      Finset.sum_le_sum hterm
    _ ≤ ((d+1 : ℕ) : ℝ)^2*E := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      have hc : ((Finset.Ico (⌊κ*(d : ℝ)⌋₊+1) (d+1)).card : ℝ)≤((d+1 : ℕ) : ℝ) := by
        exact_mod_cast (show (Finset.Ico (⌊κ*(d : ℝ)⌋₊+1) (d+1)).card≤ d+1 by simp only [Nat.card_Ico]; omega)
      have hh := mul_le_mul_of_nonneg_right hc (mul_nonneg (Nat.cast_nonneg (d+1)) hE)
      nlinarith

/-- Above the linear cutoff the complementary degree satisfies the required ratio. -/
theorem twin_large_cutoff_degree_ratio {α κ : ℝ} (hα : 0≤α) (hκ : 0≤κ)
    (hακ : 1≤(1+α)*κ) {d k : ℕ} (hkd : k≤ d) (hk : ⌊κ*(d : ℝ)⌋₊< k) :
    ((d-k : ℕ) : ℝ)≤α*k := by
  rw [Nat.cast_sub hkd]
  have hkR := (Nat.floor_lt (mul_nonneg hκ (Nat.cast_nonneg d))).mp hk
  have h1 := mul_le_mul_of_nonneg_left hkR.le (by linarith : 0≤1+α)
  have h2 := mul_le_mul_of_nonneg_right hακ (Nat.cast_nonneg d : (0 : ℝ)≤ d)
  nlinarith

/-- A uniform prime-weighted affine estimate gives the required large-divisor
power saving. The resulting exponent depends on κ and δ, not on the shift. -/
theorem twinLargeDivisorTerm_isBigO_of_primeWeighted {α κ δ K : ℝ}
    (hα : 0≤α) (hκ : 0<κ) (hακ : 1≤(1+α)*κ) (hδ : 0<δ) (hK : 0< K)
    (h : F[X]) (n₀ : ℕ)
    (hb : ∀ n : ℕ, n₀≤ n → ∀ C : F[X], C.Monic → (C.natDegree : ℝ)≤α*n →
      ‖∑' f : MonicDegree F n, (vonMangoldt (h+f.val*C) : ℝ)*(moebius f.val : ℝ)‖ ≤
        K*(Nat.card F : ℝ)^((1-δ)*(n : ℝ))) :
    twinLargeDivisorTerm κ h =O[atTop]
      (fun d : ℕ => (Nat.card F : ℝ)^((1-δ*κ/2)*(d : ℝ))) := by
  have hq : (1 : ℝ)< Nat.card F := by
    let := Fintype.ofFinite F
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast Fintype.one_lt_card (α := F)
  obtain ⟨d₀,hd₀⟩ := exists_nat_ge ((n₀ : ℝ)/κ)
  obtain ⟨d₁,hd₁⟩ := eventually_primeWeighted_polynomial_absorption hq (mul_pos hδ hκ) hK.le
  apply IsBigO.of_bound (18*K)
  filter_upwards [eventually_ge_atTop (max d₀ d₁)] with d hd
  have hinner (k : ℕ) (hk : k∈Finset.Ico (⌊κ*(d : ℝ)⌋₊+1) (d+1))
      (N : MonicDegree F (d-k)) :
      ‖∑' M : MonicDegree F k, (vonMangoldt (h+M.val*N.val) : ℝ)*(moebius M.val : ℝ)‖ ≤
        K*(Nat.card F : ℝ)^((1-δ)*(k : ℝ)) := by
    have hkd : k≤ d := by have := Finset.mem_Ico.mp hk; omega
    have hkfloor : ⌊κ*(d : ℝ)⌋₊< k := by have := Finset.mem_Ico.mp hk; omega
    have hkR : κ*(d : ℝ)< k := (Nat.floor_lt (mul_nonneg hκ.le (Nat.cast_nonneg d))).mp hkfloor
    have hnR : (n₀ : ℝ)≤κ*d := by
      have hdR : (d₀ : ℝ)≤ d := by exact_mod_cast (le_trans (le_max_left _ _) hd)
      have hh := (div_le_iff₀ hκ).mp (hd₀.trans hdR)
      nlinarith
    apply hb k (by exact_mod_cast (hnR.trans hkR.le)) N.val N.property.1
    rw [N.property.2]
    exact twin_large_cutoff_degree_ratio hα hκ.le hακ hkd hkfloor
  have he := norm_twinLargeDivisorTerm_le hκ.le hδ.le hK.le h d hinner
  have ha := hd₁ d (le_trans (le_max_right _ _) hd) 0 (Nat.zero_le d)
  simp only [Nat.zero_add] at ha
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : (0 : ℝ)≤ Nat.card F) _)]
  have hn : 0≤((d+1 : ℕ) : ℝ)^2*(K*(Nat.card F : ℝ)^((1-δ*κ)*(d : ℝ))) := by positivity
  nlinarith

end ChowlaAndTwinPrimeOverFqT
