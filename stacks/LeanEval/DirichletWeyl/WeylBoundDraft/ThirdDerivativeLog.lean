module

public import LeanEval.DirichletWeyl.WeylBoundDraft.LogPhaseSums
public import LeanEval.DirichletWeyl.WeylBoundDraft.VanDerCorputOptimization

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.ThirdDerivativeLog

/-- An arbitrary partial dyadic block, padded with zero to length `M`. -/
def padded (M K : ℕ) (e : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n ≤ K - M then e (M + n) else 0

/-- Reindexing by a natural shift, including an empty target interval. -/
theorem sum_shift (M B : ℕ) (e : ℕ → ℂ) :
    (∑ n ∈ Finset.Icc 1 (B - M), e (M + n)) = ∑ n ∈ Finset.Icc (M + 1) B, e n := by
  apply Finset.sum_bij (fun n _ => M + n)
  · intro n hn
    have hn' := Finset.mem_Icc.mp hn
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro n hn m hm hnm
    omega
  · intro n hn
    have hn' := Finset.mem_Icc.mp hn
    refine ⟨n - M, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    omega
  · intro n hn
    rfl

/-- The padded sum is exactly the partial dyadic block. -/
theorem sum_padded (M K : ℕ) (hK : K ≤ 2 * M) (e : ℕ → ℂ) :
    (∑ n ∈ Finset.Icc 1 M, padded M K e n) = ∑ n ∈ Finset.Icc (M + 1) K, e n := by
  have hlen : K - M ≤ M := by omega
  have hsub : Finset.Icc 1 (K - M) ⊆ Finset.Icc 1 M := by
    intro n hn
    have hn' := Finset.mem_Icc.mp hn
    exact Finset.mem_Icc.mpr ⟨hn'.1, hn'.2.trans hlen⟩
  have hsum : (∑ n ∈ Finset.Icc 1 (K - M), padded M K e n) =
      ∑ n ∈ Finset.Icc 1 M, padded M K e n := by
    apply Finset.sum_subset hsub
    intro n hn hnot
    have hn' := Finset.mem_Icc.mp hn
    have hh : ¬n ≤ K - M := by
      intro hh
      exact hnot (Finset.mem_Icc.mpr ⟨hn'.1, hh⟩)
    simp [padded, hh]
  rw [← hsum]
  have he : (∑ n ∈ Finset.Icc 1 (K - M), padded M K e n) =
      ∑ n ∈ Finset.Icc 1 (K - M), e (M + n) := by
    apply Finset.sum_congr rfl
    intro n hn
    simp [padded, (Finset.mem_Icc.mp hn).2]
  rw [he]
  exact sum_shift M K e

/-- Zero padding preserves a unit bound on each summand. -/
theorem norm_padded_le (M K : ℕ) (e : ℕ → ℂ) (he : ∀ n, ‖e n‖ ≤ 1) (n : ℕ) :
    ‖padded M K e n‖ ≤ 1 := by
  unfold padded
  split_ifs
  · exact he _
  · simp

/-- Exact padded correlation, including shifts beyond the unpadded length. -/
theorem correlation_padded (M K h : ℕ) (hK : K ≤ 2 * M) (e : ℕ → ℂ) :
    (∑ n ∈ Finset.Icc 1 (M - h), padded M K e (n + h) * starRingEnd ℂ (padded M K e n)) =
      ∑ n ∈ Finset.Icc (M + 1) (K - h), e (n + h) * starRingEnd ℂ (e n) := by
  have hlen : K - M - h ≤ M - h := by omega
  have hsub : Finset.Icc 1 (K - M - h) ⊆ Finset.Icc 1 (M - h) := by
    intro n hn
    have hn' := Finset.mem_Icc.mp hn
    exact Finset.mem_Icc.mpr ⟨hn'.1, hn'.2.trans hlen⟩
  have hsum : (∑ n ∈ Finset.Icc 1 (K - M - h),
      padded M K e (n + h) * starRingEnd ℂ (padded M K e n)) =
      ∑ n ∈ Finset.Icc 1 (M - h), padded M K e (n + h) * starRingEnd ℂ (padded M K e n) := by
    apply Finset.sum_subset hsub
    intro n hn hnot
    have hn' := Finset.mem_Icc.mp hn
    have hh : ¬n + h ≤ K - M := by
      intro hh
      exact hnot (Finset.mem_Icc.mpr ⟨hn'.1, by omega⟩)
    simp [padded, hh]
  rw [← hsum]
  have he : (∑ n ∈ Finset.Icc 1 (K - M - h),
      padded M K e (n + h) * starRingEnd ℂ (padded M K e n)) =
      ∑ n ∈ Finset.Icc 1 (K - M - h), e (M + n + h) * starRingEnd ℂ (e (M + n)) := by
    apply Finset.sum_congr rfl
    intro n hn
    have hn' := Finset.mem_Icc.mp hn
    have hnh : n + h ≤ K - M := by omega
    have hnK : n ≤ K - M := by omega
    simp [padded, hnh, hnK, Nat.add_assoc]
  rw [he, show K - M - h = K - h - M by omega]
  exact sum_shift M (K - h) (fun n => e (n + h) * starRingEnd ℂ (e n))

/-- A partial block inherits the optimized differencing estimate from its actual correlations. -/
theorem block_of_correlations (M K : ℕ) (hM : 1 ≤ M) (hK : K ≤ 2 * M)
    (t C : ℝ) (ht : 2 ≤ t) (hC : 1 ≤ C) (e : ℕ → ℂ)
    (he : ∀ n, ‖e n‖ ≤ 1)
    (hcorr : ∀ h : ℕ, 1 ≤ h → h < M →
      ‖∑ n ∈ Finset.Icc (M + 1) (K - h), e (n + h) * starRingEnd ℂ (e n)‖ ≤
        C * ((t * (h : ℝ) / M) ^ (1 / 2 : ℝ) + ((M : ℝ) ^ 3 / (t * h)) ^ (1 / 2 : ℝ))) :
    ‖∑ n ∈ Finset.Icc (M + 1) K, e n‖ ≤
      (4 * (C + 1)) * (t ^ (1 / 6 : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) + t ^ (-(1 / 6 : ℝ)) * M) := by
  rw [← sum_padded M K hK e]
  apply VanDerCorputOptimization.norm_sum_le_third_derivative M hM t C ht hC
    (padded M K e) (fun n _ => norm_padded_le M K e he n)
  intro h hh hhM
  rw [correlation_padded M K h hK e]
  exact hcorr h hh hhM

/-- Third-derivative cancellation for every partial logarithmic dyadic block. -/
theorem log_block_bound {t : ℝ} (ht : 2 ≤ t) {M K : ℕ} (hM : 1 ≤ M)
    (hMK : M ≤ K) (hK : K ≤ 2 * M) :
    ‖∑ n ∈ Finset.Ioc M K, LogPhaseSums.e t n‖ ≤
      80004 * (t ^ (1 / 6 : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) + t ^ (-(1 / 6 : ℝ)) * M) := by
  have hI (B : ℕ) : Finset.Icc (M + 1) B = Finset.Ioc M B := by ext n; simp
  have h := block_of_correlations M K hM hK t 20000 ht (by norm_num)
    (LogPhaseSums.e t) (fun n => (LogPhaseSums.norm_e t n).le) (by
      intro h hh hhM
      rw [hI]
      exact LogPhaseSums.correlation_bound_rpow (by linarith) hM hMK hK hh hhM.le)
  norm_num only [hI, show (4 : ℝ) * (20000 + 1) = 80004 by norm_num] at h
  exact h

/-- An absolute constant for the actual logarithmic third-derivative estimate. -/
theorem third_derivative_log : ∃ D : ℝ, 0 < D ∧ ∀ (t : ℝ), 2 ≤ t →
    ∀ (M K : ℕ), 1 ≤ M → M ≤ K → K ≤ 2 * M →
      ‖∑ n ∈ Finset.Ioc M K,
        Complex.exp (2 * Real.pi * Complex.I * (LogPhase.phase t n : ℝ))‖ ≤
        D * (t ^ (1 / 6 : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) + t ^ (-(1 / 6 : ℝ)) * M) := by
  refine ⟨80004, by norm_num, ?_⟩
  intro t ht M K hM hMK hK
  exact log_block_bound ht hM hMK hK

end DirichletWeylBound.ThirdDerivativeLog
