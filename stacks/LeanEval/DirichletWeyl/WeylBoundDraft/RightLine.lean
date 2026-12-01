module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation

set_option maxSynthPendingDepth 3

@[expose] public section

/-!
# Uniform bounds in the half-plane of absolute convergence

The majorant depends only on the real boundary of the half-plane, not on the
modulus, character, or imaginary part. The continued L-function is identified
with its Dirichlet series only where that series converges absolutely.
-/

open Complex

namespace DirichletWeylBound

/-- The norm sum of the Dirichlet series with every coefficient equal to one. -/
noncomputable def rightLineMajorant (σ : ℝ) : ℝ :=
  ∑' n : ℕ, ‖LSeries.term (fun _ ↦ (1 : ℂ)) (σ : ℂ) n‖

theorem rightLineMajorant_nonneg (σ : ℝ) : 0 ≤ rightLineMajorant σ :=
  tsum_nonneg fun _ ↦ norm_nonneg _

theorem norm_LFunction_le_rightLineMajorant {σ : ℝ} (hσ : 1 < σ)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : σ ≤ s.re) :
    ‖χ.LFunction s‖ ≤ rightLineMajorant σ := by
  have hsum : Summable (fun n : ℕ ↦
      ‖LSeries.term (fun _ ↦ (1 : ℂ)) (σ : ℂ) n‖) := by
    exact (LSeriesSummable_of_bounded_of_one_lt_real
      (f := fun _ ↦ (1 : ℂ)) (m := 1) (fun _ _ ↦ by simp) hσ).norm
  have hmajor (n : ℕ) :
      ‖LSeries.term (χ ·) s n‖ ≤ ‖LSeries.term (fun _ ↦ (1 : ℂ)) (σ : ℂ) n‖ := by
    apply (LSeries.norm_term_le (g := fun _ ↦ (1 : ℂ)) s
      (by simpa using χ.norm_le_one (n : ZMod q))).trans
    exact LSeries.norm_term_le_of_re_le_re (fun _ ↦ (1 : ℂ)) (by simpa using hs) n
  have hχsum : Summable (fun n : ℕ ↦ ‖LSeries.term (χ ·) s n‖) :=
    hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hmajor
  rw [DirichletCharacter.LFunction_eq_LSeries χ (hσ.trans_le hs), LSeries]
  exact (norm_tsum_le_tsum_norm hχsum).trans (hχsum.tsum_le_tsum hmajor hsum)

/-- One constant bounds all Dirichlet L-functions in any fixed right half-plane. -/
theorem exists_uniform_right_halfplane_bound (σ : ℝ) (hσ : 1 < σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (s : ℂ), σ ≤ s.re → ‖χ.LFunction s‖ ≤ C := by
  exact ⟨rightLineMajorant σ, rightLineMajorant_nonneg σ,
    fun _ _ χ _ hs ↦ norm_LFunction_le_rightLineMajorant hσ χ hs⟩

/-- The absolute-convergence boundary used in Gaussian strip extraction. -/
theorem exists_uniform_three_halves_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (t : ℝ), ‖χ.LFunction (3 / 2 + I * t)‖ ≤ C := by
  refine ⟨rightLineMajorant (3 / 2), rightLineMajorant_nonneg _, fun q _ χ t ↦ ?_⟩
  apply norm_LFunction_le_rightLineMajorant (by norm_num : (1 : ℝ) < 3 / 2) χ
  norm_num

end DirichletWeylBound
