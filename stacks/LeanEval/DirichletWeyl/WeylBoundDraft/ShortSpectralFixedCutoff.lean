module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactJetBounds
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Real Set
open scoped ContDiff
namespace DirichletWeylBound.ShortSpectralFixedCutoff

/-- Fixed physical-v cutoff, identically one on [-1,1] and zero off [-2,2]. -/
def cutoff (v : ℝ) : ℝ := Real.smoothTransition (2+v)*Real.smoothTransition (2-v)

lemma nonneg (v : ℝ) : 0 ≤ cutoff v :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

lemma le_one (v : ℝ) : cutoff v ≤ 1 := by
  exact (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (by norm_num)

lemma eq_one {v : ℝ} (hv : |v| ≤ 1) : cutoff v=1 := by
  obtain ⟨hl,hr⟩ := abs_le.mp hv
  rw [cutoff,Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith),one_mul]

lemma support_subset : Function.support cutoff ⊆ Icc (-2) 2 := by
  intro v hv
  constructor
  · by_contra h
    exact hv (by rw [cutoff,Real.smoothTransition.zero_of_nonpos (by linarith),zero_mul])
  · by_contra h
    exact hv (by rw [cutoff,Real.smoothTransition.zero_of_nonpos (x := 2-v) (by linarith),mul_zero])

lemma smooth : ContDiff ℝ ∞ cutoff :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

lemma compact : HasCompactSupport cutoff :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc support_subset

lemma exists_deriv_bound : ∃ D : ℝ, 0<D ∧ ∀ v, ‖deriv cutoff v‖ ≤ D := by
  obtain ⟨D,hD⟩ := compact.deriv.exists_bound_of_continuous (smooth.continuous_deriv (by simp))
  exact ⟨|D|+1,by positivity,fun v => (hD v).trans (by linarith [le_abs_self D])⟩

end DirichletWeylBound.ShortSpectralFixedCutoff
