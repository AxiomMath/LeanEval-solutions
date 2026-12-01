module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
open Complex Set Metric
open scoped ContDiff
namespace DirichletWeylBound.ShortSmallCutoff

def bump : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩
def cutoff (u : ℝ) : ℂ := (bump u : ℝ)

lemma smooth : ContDiff ℝ ∞ cutoff := Complex.ofRealCLM.contDiff.comp bump.contDiff
lemma compact : HasCompactSupport cutoff := bump.hasCompactSupport.comp_left Complex.ofReal_zero

lemma support_subset : Function.support cutoff ⊆ Icc (-2 : ℝ) 2 := by
  intro u hu
  have hb : u ∈ Function.support bump := by
    intro hz
    apply hu
    simp only [cutoff,hz,Complex.ofReal_zero]
  rw [bump.support_eq] at hb
  have h : |u|<2 := by simpa [Metric.mem_ball,Real.dist_eq,bump] using hb
  exact abs_le.mp h.le

lemma one {u : ℝ} (hu : |u|≤1) : cutoff u=1 := by
  have h := bump.one_of_mem_closedBall (x := u) (by simpa [Metric.mem_closedBall,Real.dist_eq,bump] using hu)
  simp only [cutoff,h,Complex.ofReal_one]

lemma norm_le_one (u : ℝ) : ‖cutoff u‖≤1 := by
  rw [cutoff,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg bump.nonneg]
  exact bump.le_one

lemma norm_complement_le_one (u : ℝ) : ‖1-cutoff u‖≤1 := by
  rw [cutoff,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr bump.le_one)]
  linarith [bump.nonneg (x := u)]

lemma exists_derivative_bound (n : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ j≤n, ∀ u : ℝ, ‖iteratedDeriv j cutoff u‖≤C := by
  have key : ∀ j : ℕ, ∃ C : ℝ, ∀ u, ‖iteratedFDeriv ℝ j cutoff u‖ ≤ C := fun j => by
    obtain ⟨C,h⟩ := (compact.iteratedFDeriv j).exists_bound_of_continuous
      (smooth.continuous_iteratedFDeriv (by exact_mod_cast le_top))
    exact ⟨C,h⟩
  choose C hC using key
  refine ⟨∑ i ∈ Finset.range (n+1), |C i| + 1, by positivity, fun j hj u => ?_⟩
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have h1 : |C j| ≤ ∑ i ∈ Finset.range (n+1), |C i| :=
    Finset.single_le_sum (f := fun i => |C i|) (fun i _ => abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  linarith [hC j u, le_abs_self (C j)]

end DirichletWeylBound.ShortSmallCutoff
