module
public import Mathlib.Analysis.MellinInversion

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.CompactScalarMellin
open Complex Real MeasureTheory Filter Set Asymptotics
open scoped Topology

lemma isBigO_top {f : ℝ → ℂ} {a b : ℝ} (hs : Function.support f ⊆ Icc a b) (r : ℝ) :
    f =O[atTop] (fun x : ℝ => x ^ r) := by
  apply IsBigO.of_bound 0
  filter_upwards [eventually_gt_atTop b] with x hx
  have hf : f x = 0 := by
    by_contra h
    exact (not_le_of_gt hx) (hs h).2
  simp [hf]

lemma isBigO_zero {f : ℝ → ℂ} {a b : ℝ} (ha : 0 < a)
    (hs : Function.support f ⊆ Icc a b) (r : ℝ) :
    f =O[𝓝[>] 0] (fun x : ℝ => x ^ r) := by
  apply IsBigO.of_bound 0
  filter_upwards [(eventually_lt_nhds ha).filter_mono nhdsWithin_le_nhds] with x hx
  have hf : f x = 0 := by
    by_contra h
    exact (not_le_of_gt hx) (hs h).1
  simp [hf]

lemma convergent {f : ℝ → ℂ} (hf : Continuous f) {a b : ℝ} (ha : 0 < a)
    (hs : Function.support f ⊆ Icc a b) (s : ℂ) : MellinConvergent f s := by
  exact mellinConvergent_of_isBigO_rpow
    (hf.continuousOn.locallyIntegrableOn measurableSet_Ioi)
    (isBigO_top hs (-(s.re + 1))) (by linarith)
    (isBigO_zero ha hs (-(s.re - 1))) (by linarith)

/-- Every genuine positive compact Mellin transform is entire. -/
lemma differentiable {f : ℝ → ℂ} (hf : Continuous f) {a b : ℝ} (ha : 0 < a)
    (hs : Function.support f ⊆ Icc a b) : Differentiable ℂ (mellin f) := by
  intro s
  exact mellin_differentiableAt_of_isBigO_rpow
    (hf.continuousOn.locallyIntegrableOn measurableSet_Ioi)
    (isBigO_top hs (-(s.re + 1))) (by linarith)
    (isBigO_zero ha hs (-(s.re - 1))) (by linarith)

end DirichletWeylBound.CompactScalarMellin
