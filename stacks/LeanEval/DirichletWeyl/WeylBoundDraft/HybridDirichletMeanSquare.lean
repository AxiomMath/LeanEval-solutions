module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ProgressionLogSpacing
public import LeanEval.DirichletWeyl.WeylBoundDraft.HybridCharacterMeanSquare

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.HybridDirichletMeanSquare

open Complex MeasureTheory CharacterLargeSieve HybridCharacterMeanSquare

variable {q : ℕ} [NeZero q]

/-- Character-averaged Dirichlet-polynomial mean square with a logarithmic length error. -/
theorem hybrid_mean_square_le (N : ℕ) (a : ℕ → ℂ) (T : ℝ) (hT : 0 ≤ T) :
    (∑ χ : DirichletCharacter ℂ q, ∫ t in -T..T,
      ‖characterPolynomial (Finset.Icc 1 N) a (fun n => -Real.log (n : ℝ)) χ t‖ ^ 2) ≤
      (2 * (q : ℝ) * T + 4 * (N : ℝ) * (1 + Real.log (N + 1 : ℝ))) *
        ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  classical
  have hq : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hl : 0 ≤ Real.log (N + 1 : ℝ) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hf : Set.InjOn (fun n : ℕ => -Real.log (n : ℝ)) (Finset.Icc 1 N : Set ℕ) := by
    intro m hm n hn he
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    exact_mod_cast Real.log_injOn_pos hm0 hn0 (neg_injective he)
  have hrow : ∀ u : (ZMod q)ˣ, ∀ m ∈ unitBucket (Finset.Icc 1 N) u,
      ∑ n ∈ unitBucket (Finset.Icc 1 N) u,
        1 / |-Real.log (m : ℝ) - -Real.log (n : ℝ)| ≤
          (2 * (N : ℝ) / q) * (1 + Real.log (N + 1 : ℝ)) := by
    intro u m hm
    simpa only [neg_sub_neg, abs_sub_comm] using
      ProgressionLogSpacing.reciprocal_log_bucket_row_le N u m hm
  have h := hybrid_mean_square_of_bucket_rows (Finset.Icc 1 N) a
    (fun n => -Real.log (n : ℝ)) hf _ (by positivity) hrow (-T) T (by linarith)
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun n hn => sq_nonneg _))
  have ht : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  calc
    _ ≤ (q : ℝ) * (T - -T + 2 * ((2 * (N : ℝ) / q) *
        (1 + Real.log (N + 1 : ℝ)))) := mul_le_mul_of_nonneg_right ht (by
          simp only [sub_neg_eq_add]
          positivity)
    _ = _ := by field_simp; ring

end DirichletWeylBound.HybridDirichletMeanSquare
