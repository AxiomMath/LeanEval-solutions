import Mathlib
import LeanEval.Chowla.ChowlaDraft.RegularizedMobiusCoefficients
import LeanEval.Chowla.ChowlaDraft.VonMangoldtConvolution
import LeanEval.Chowla.ChowlaDraft.WeightedTwinCount

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

section

/-!
# Exact divisor identity for the weighted twin count

Equation 6.19: the exact weighted twin divisor identity, the progression discrepancy relative to the coprime main term, and the exact small/large-modulus split with main/error decomposition.
-/

namespace ChowlaAndTwinPrimeOverFqT

open _root_.Polynomial UniqueFactorizationMonoid
open scoped Polynomial BigOperators Classical

variable {F : Type*} [Field F] [Finite F]

/-- The divisor-degree form of the polynomial von Mangoldt convolution, including the unit. -/
theorem vonMangoldt_eq_neg_tsum_moebius_mul_natDegree {f : F[X]} (hf : f.Monic) :
    (vonMangoldt f : ℤ) = -∑' M : monicDivisors f,
      moebius (M : F[X]) * ((M : F[X]).natDegree : ℤ) := by
  let : Fintype (monicDivisors f) := (finite_monicDivisors hf.ne_zero).fintype
  rw [vonMangoldt_eq_tsum_moebius_mul_natDegree_div hf]
  have hdeg (M : monicDivisors f) := natDegree_div_eq_sub_int hf M.prop.1 M.prop.2
  simp_rw [hdeg]
  rw [tsum_fintype, tsum_fintype]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hsum := tsum_moebius_monicDivisors hf
  rw [tsum_fintype] at hsum
  rw [hsum]
  split_ifs with h
  · subst f
    simp
  · simp

/-- Real-valued form of the divisor-degree convolution. -/
theorem vonMangoldt_eq_neg_tsum_moebius_mul_natDegree_real {f : F[X]} (hf : f.Monic) :
    (vonMangoldt f : ℝ) = -∑' M : monicDivisors f,
      (moebius (M : F[X]) : ℝ) * ((M : F[X]).natDegree : ℝ) := by
  let : Fintype (monicDivisors f) := (finite_monicDivisors hf.ne_zero).fintype
  have h := congrArg (fun z : ℤ => (z : ℝ)) (vonMangoldt_eq_neg_tsum_moebius_mul_natDegree hf)
  simpa only [tsum_fintype, Int.cast_natCast, Int.cast_neg, Int.cast_sum, Int.cast_mul] using h

/-- Reindex a two-variable divisor weight by both monic factor degrees. -/
theorem tsum_monicDegree_divisors_weighted (d : ℕ) (W : F[X] → F[X] → ℝ) :
    (∑' f : MonicDegree F d, ∑' M : monicDivisors (f : F[X]), W f M) =
      ∑ k ∈ Finset.range (d+1), ∑' M : MonicDegree F k,
        ∑' N : MonicDegree F (d-k), W ((N : F[X])*(M : F[X])) M := by
  let : ∀ n : ℕ, Fintype (MonicDegree F n) := fun n =>
    @Fintype.ofFinite _ (finiteMonicNatDegree (F := F) n)
  let : ∀ f : MonicDegree F d, Fintype (monicDivisors (f : F[X])) :=
    fun f => (finite_monicDivisors f.prop.1.ne_zero).fintype
  simp only [tsum_fintype]
  calc
    _ = ∑ z : (f : MonicDegree F d) × monicDivisors (f : F[X]), W z.1 z.2 :=
      (Fintype.sum_sigma _).symm
    _ = ∑ z : (k : Fin (d+1)) × (MonicDegree F k × MonicDegree F (d-k)),
        W ((z.2.1 : F[X])*(z.2.2 : F[X])) z.2.1 :=
      ((monicFactorPairsEquiv (F := F) d).sum_comp (fun z => W z.1 z.2)).symm
    _ = ∑ k : Fin (d+1), ∑ M : MonicDegree F k, ∑ N : MonicDegree F (d-k),
        W ((N : F[X])*(M : F[X])) M := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro k _
      rw [Fintype.sum_prod_type]
      simp only [mul_comm]
    _ = _ := Fin.sum_univ_eq_sum_range (fun k : ℕ =>
      ∑ M : MonicDegree F k, ∑ N : MonicDegree F (d-k), W ((N : F[X])*(M : F[X])) M) (d+1)

/-- Exact weighted twin-prime divisor identity (Equation 6.19). No bound on the shift
is needed for this finite convolution identity. -/
theorem weightedTwinCount_eq_divisor_sum (d : ℕ) (h : F[X]) :
    (Submission.ChowlaAndTwinPrimeOverFqT.weightedTwinCount d h : ℝ) =
      -∑ k ∈ Finset.range (d+1), (k : ℝ) *
        ∑' M : MonicDegree F k, (moebius (M : F[X]) : ℝ) *
          ∑' N : MonicDegree F (d-k), (vonMangoldt (h+(N : F[X])*(M : F[X])) : ℝ) := by
  let : ∀ n : ℕ, Fintype (MonicDegree F n) := fun n =>
    @Fintype.ofFinite _ (finiteMonicNatDegree (F := F) n)
  have hΛ (f : MonicDegree F d) := vonMangoldt_eq_neg_tsum_moebius_mul_natDegree_real f.prop.1
  calc
    _ = ∑' f : MonicDegree F d, (vonMangoldt (f : F[X]) : ℝ) *
        (vonMangoldt ((f : F[X])+h) : ℝ) := by
      rw [Submission.ChowlaAndTwinPrimeOverFqT.weightedTwinCount]
      simp only [tsum_fintype, Nat.cast_sum, Nat.cast_mul]
    _ = -∑' f : MonicDegree F d, ∑' M : monicDivisors (f : F[X]),
        (moebius (M : F[X]) : ℝ)*((M : F[X]).natDegree : ℝ)*
          (vonMangoldt ((f : F[X])+h) : ℝ) := by
      simp_rw [hΛ, neg_mul, tsum_mul_right, tsum_neg]
    _ = -∑ k ∈ Finset.range (d+1), ∑' M : MonicDegree F k,
        ∑' N : MonicDegree F (d-k),
          (moebius (M : F[X]) : ℝ)*((M : F[X]).natDegree : ℝ)*
            (vonMangoldt ((N : F[X])*(M : F[X])+h) : ℝ) := by
      rw [tsum_monicDegree_divisors_weighted d (fun f M : F[X] =>
        (moebius M : ℝ)*(M.natDegree : ℝ)*(vonMangoldt (f+h) : ℝ))]
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      simp only [tsum_fintype, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro M _
      apply Finset.sum_congr rfl
      intro N _
      rw [M.prop.2, add_comm h ((N : F[X])*(M : F[X]))]
      ring

/-- The progression sum attached to a monic divisor. -/
noncomputable def twinDivisorProgression (d : ℕ) (h M : F[X]) : ℝ :=
  ∑' N : MonicDegree F (d-M.natDegree), (vonMangoldt (h+(N : F[X])*M) : ℝ)

/-- Contribution of one modulus degree to the weighted twin divisor identity. -/
noncomputable def twinDivisorDegreeTerm (d : ℕ) (h : F[X]) (k : ℕ) : ℝ :=
  (k : ℝ)*∑' M : MonicDegree F k, (moebius (M : F[X]) : ℝ)*twinDivisorProgression d h M

/-- Progression discrepancy relative to the coprime main term. For noncoprime
moduli this is the entire progression sum; no estimate is asserted. -/
noncomputable def twinDivisorProgressionError (d : ℕ) (h M : F[X]) : ℝ :=
  twinDivisorProgression d h M -
    if IsCoprime M h then (Nat.card F : ℝ)^d/(polynomialTotient M : ℝ) else 0

/-- Weighted discrepancy at one modulus degree. -/
noncomputable def twinDivisorDegreeError (d : ℕ) (h : F[X]) (k : ℕ) : ℝ :=
  (k : ℝ)*∑' M : MonicDegree F k, (moebius (M : F[X]) : ℝ)*twinDivisorProgressionError d h M

/-- The exact divisor identity in degree-term notation. -/
theorem weightedTwinCount_eq_neg_sum_degreeTerm (d : ℕ) (h : F[X]) :
    (Submission.ChowlaAndTwinPrimeOverFqT.weightedTwinCount d h : ℝ) =
      -∑ k ∈ Finset.range (d+1), twinDivisorDegreeTerm d h k := by
  rw [weightedTwinCount_eq_divisor_sum]
  simp only [twinDivisorDegreeTerm, twinDivisorProgression]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  congr 1
  apply tsum_congr
  intro M
  rw [M.prop.2]

/-- Reordering a degree block puts the Möbius-weighted modulus sum on the inside,
as used for the large-modulus range in Equation 6.22. -/
theorem twinDivisorDegreeTerm_eq_reordered (d k : ℕ) (h : F[X]) :
    twinDivisorDegreeTerm d h k = (k : ℝ) *
      ∑' N : MonicDegree F (d-k), ∑' M : MonicDegree F k,
        (moebius (M : F[X]) : ℝ)*(vonMangoldt (h+(M : F[X])*(N : F[X])) : ℝ) := by
  let : ∀ n : ℕ, Fintype (MonicDegree F n) := fun n =>
    @Fintype.ofFinite _ (finiteMonicNatDegree (F := F) n)
  have hprog (M : MonicDegree F k) : twinDivisorProgression d h M =
      ∑' N : MonicDegree F (d-k), (vonMangoldt (h+(N : F[X])*(M : F[X])) : ℝ) := by
    unfold twinDivisorProgression
    rw [M.prop.2]
  unfold twinDivisorDegreeTerm
  simp_rw [hprog]
  simp only [tsum_fintype, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_comm]

/-- Exact small/large-modulus split at an arbitrary natural cutoff. -/
theorem weightedTwinCount_eq_cutoff_split (d K : ℕ) (hK : K≤ d) (h : F[X]) :
    (Submission.ChowlaAndTwinPrimeOverFqT.weightedTwinCount d h : ℝ) =
      -(∑ k ∈ Finset.range (K+1), twinDivisorDegreeTerm d h k) -
        ∑ k ∈ Finset.Ico (K+1) (d+1), twinDivisorDegreeTerm d h k := by
  rw [weightedTwinCount_eq_neg_sum_degreeTerm,
    ← Finset.sum_range_add_sum_Ico (twinDivisorDegreeTerm d h) (Nat.add_le_add_right hK 1)]
  ring

/-- Separating the coprime main term at one degree gives the exact discrepancy. -/
theorem twinDivisorDegreeTerm_eq_main_add_error (d k : ℕ) (h : F[X]) :
    twinDivisorDegreeTerm d h k =
      (Nat.card F : ℝ)^d*((k : ℝ)*rawMobiusTotientCoefficient h k)+twinDivisorDegreeError d h k := by
  let : Fintype (MonicDegree F k) := @Fintype.ofFinite _ (finiteMonicNatDegree (F := F) k)
  have he (M : MonicDegree F k) :
      (moebius (M : F[X]) : ℝ)*twinDivisorProgression d h M =
        (Nat.card F : ℝ)^d*coprimeMobiusTotientWeight h M +
          (moebius (M : F[X]) : ℝ)*twinDivisorProgressionError d h M := by
    unfold twinDivisorProgressionError coprimeMobiusTotientWeight
    split_ifs <;> ring
  simp only [twinDivisorDegreeTerm, twinDivisorDegreeError, rawMobiusTotientCoefficient, tsum_fintype]
  simp_rw [he]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Exact main/error decomposition for the small-modulus part of the twin divisor
sum. Both progression discrepancies and the large-modulus contribution remain explicit. -/
theorem weightedTwinCount_eq_main_error_large (d K : ℕ) (hK : K≤ d) (h : F[X]) :
    (Submission.ChowlaAndTwinPrimeOverFqT.weightedTwinCount d h : ℝ) =
      -(Nat.card F : ℝ)^d*(∑ k ∈ Finset.range (K+1), (k : ℝ)*rawMobiusTotientCoefficient h k) -
      (∑ k ∈ Finset.range (K+1), twinDivisorDegreeError d h k) -
      ∑ k ∈ Finset.Ico (K+1) (d+1), twinDivisorDegreeTerm d h k := by
  have hsmall : (∑ k ∈ Finset.range (K+1), twinDivisorDegreeTerm d h k) =
      (Nat.card F : ℝ)^d*(∑ k ∈ Finset.range (K+1), (k : ℝ)*rawMobiusTotientCoefficient h k) +
        ∑ k ∈ Finset.range (K+1), twinDivisorDegreeError d h k := by
    simp_rw [twinDivisorDegreeTerm_eq_main_add_error]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [weightedTwinCount_eq_cutoff_split d K hK h, hsmall]
  ring

end ChowlaAndTwinPrimeOverFqT
