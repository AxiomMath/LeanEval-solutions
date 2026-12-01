module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharacterLargeSieve
public import LeanEval.DirichletWeyl.WeylBoundDraft.ExponentialMeanSquare

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.HybridCharacterMeanSquare

open Complex MeasureTheory CharacterMoments CharacterLargeSieve ExponentialMeanSquare

variable {q : ℕ} [NeZero q]

noncomputable def characterPolynomial (s : Finset ℕ) (a : ℕ → ℂ) (f : ℕ → ℝ)
    (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  ∑ n ∈ s, a n * wave (f n) t * χ (n : ZMod q)

omit [NeZero q] in
theorem continuous_characterPolynomial (s : Finset ℕ) (a : ℕ → ℂ) (f : ℕ → ℝ)
    (χ : DirichletCharacter ℂ q) : Continuous (characterPolynomial s a f χ) := by
  unfold characterPolynomial
  exact continuous_finsetSum s fun n _ =>
    (continuous_const.mul (continuous_wave _)).mul continuous_const

theorem character_parseval_time (s : Finset ℕ) (a : ℕ → ℂ) (f : ℕ → ℝ) (t : ℝ) :
    (∑ χ : DirichletCharacter ℂ q, ‖characterPolynomial s a f χ t‖ ^ 2) =
      (q.totient : ℝ) * ∑ u : (ZMod q)ˣ, ‖exponentialSum (unitBucket s u) a f t‖ ^ 2 := by
  have h := character_parseval (q := q)
    (bucketCoefficients s (fun n => a n * wave (f n) t))
  simpa only [bucket_characterSum, characterPolynomial, bucketCoefficients, exponentialSum] using h

theorem character_integral_identity (s : Finset ℕ) (a : ℕ → ℂ) (f : ℕ → ℝ) (A B : ℝ) :
    (∑ χ : DirichletCharacter ℂ q, ∫ t in A..B, ‖characterPolynomial s a f χ t‖ ^ 2) =
      (q.totient : ℝ) * ∑ u : (ZMod q)ˣ,
        ∫ t in A..B, ‖exponentialSum (unitBucket s u) a f t‖ ^ 2 := by
  rw [← intervalIntegral.integral_finsetSum]
  · simp_rw [character_parseval_time]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
    intro u hu
    exact ((continuous_exponentialSum _ _ _).norm.pow 2).intervalIntegrable _ _
  · intro χ hχ
    exact ((continuous_characterPolynomial _ _ _ _).norm.pow 2).intervalIntegrable _ _

/-- Hybrid mean square from the row bound within a residue class, with no extra height factor. -/
theorem hybrid_mean_square_of_bucket_rows (s : Finset ℕ) (a : ℕ → ℂ) (f : ℕ → ℝ)
    (hf : Set.InjOn f (s : Set ℕ)) (R : ℝ) (hR : 0 ≤ R)
    (hrow : ∀ u : (ZMod q)ˣ, ∀ m ∈ unitBucket s u,
      ∑ n ∈ unitBucket s u, 1 / |f m - f n| ≤ R)
    (A B : ℝ) (hAB : A ≤ B) :
    (∑ χ : DirichletCharacter ℂ q, ∫ t in A..B, ‖characterPolynomial s a f χ t‖ ^ 2) ≤
      (q.totient : ℝ) * (B - A + 2 * R) * ∑ n ∈ s, ‖a n‖ ^ 2 := by
  classical
  rw [character_integral_identity]
  calc
    _ ≤ (q.totient : ℝ) * ∑ u : (ZMod q)ˣ,
        (B - A + 2 * R) * ∑ n ∈ unitBucket s u, ‖a n‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply Finset.sum_le_sum
      intro u hu
      have hi : Set.InjOn f (unitBucket s u : Set ℕ) :=
        hf.mono (by intro n hn; exact (Finset.mem_filter.mp hn).1)
      exact mean_square_le_of_row_sum _ a f hi R (hrow u) A B
    _ = (q.totient : ℝ) * (B - A + 2 * R) *
        (∑ u : (ZMod q)ˣ, ∑ n ∈ unitBucket s u, ‖a n‖ ^ 2) := by
      rw [← Finset.mul_sum]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_bucket_energy_le s a) (by positivity)

end DirichletWeylBound.HybridCharacterMeanSquare
