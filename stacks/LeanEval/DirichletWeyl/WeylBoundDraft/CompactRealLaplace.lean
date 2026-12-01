module
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.CompactRealLaplace
open Complex MeasureTheory Set Filter
open scoped Topology

/-- Genuine compact real Laplace integral. -/
def transform (g : ℝ → ℂ) (s : ℂ) : ℂ := ∫ x : ℝ,g x*Complex.exp (-s*(x:ℂ))

/-- Local compact domination supplies the true parameter derivative. -/
lemma hasDerivAt_transform {g : ℝ → ℂ} (hg : Continuous g) (hgc : HasCompactSupport g) (z : ℂ) :
    HasDerivAt (transform g) (∫ x : ℝ,-(x:ℂ)*g x*Complex.exp (-z*(x:ℂ))) z := by
  let F := fun (w : ℂ) (x : ℝ)=>g x*Complex.exp (-w*(x:ℂ))
  let F' := fun (w : ℂ) (x : ℝ)=>-(x:ℂ)*g x*Complex.exp (-w*(x:ℂ))
  have hf (w : ℂ) : Continuous (F w) := by unfold F; fun_prop
  have hf' (w : ℂ) : Continuous (F' w) := by unfold F'; fun_prop
  have hj : Continuous (fun v : ℂ × ℝ=>F' v.1 v.2) := by unfold F'; fun_prop
  obtain ⟨C,hC⟩ := ((isCompact_closedBall z 1).prod hgc).exists_bound_of_continuousOn hj.continuousOn
  let B : ℝ → ℝ := (tsupport g).indicator (fun _=>max C 0)
  have hB : Integrable B :=
    (integrableOn_const hgc.measure_lt_top.ne).integrable_indicator hgc.measurableSet
  have hdom : ∀ᵐ x : ℝ,∀w ∈ Metric.ball z 1,‖F' w x‖ ≤ B x := by
    filter_upwards [] with x w hw
    by_cases hx : x ∈ tsupport g
    · change ‖F' w x‖ ≤ (tsupport g).indicator (fun _=>max C 0) x
      rw [Set.indicator_of_mem hx]
      exact (hC (w,x) ⟨Metric.ball_subset_closedBall hw,hx⟩).trans (le_max_left _ _)
    · simp only [B,Set.indicator_of_notMem hx,F',image_eq_zero_of_notMem_tsupport hx,mul_zero,zero_mul,norm_zero,le_refl]
  have hd : ∀ᵐ x : ℝ,∀w ∈ Metric.ball z 1,HasDerivAt (fun w=>F w x) (F' w x) w := by
    filter_upwards [] with x w hw
    have h := (((hasDerivAt_id w).neg.mul_const (x:ℂ)).cexp).const_mul (g x)
    have e : (fun w => F w x) = fun y => g x * Complex.exp ((-id) y * (x:ℂ)) := rfl
    rw [e]
    refine h.congr_deriv ?_
    simp only [F', Pi.neg_apply, id_eq]
    ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z zero_lt_one) (Eventually.of_forall (fun w=>(hf w).aestronglyMeasurable))
    ((hf z).integrable_of_hasCompactSupport hgc.mul_right) (hf' z).aestronglyMeasurable hdom hB hd).2

lemma differentiable_transform {g : ℝ → ℂ} (hg : Continuous g) (hgc : HasCompactSupport g) :
    Differentiable ℂ (transform g) := fun z=>(hasDerivAt_transform hg hgc z).differentiableAt

end DirichletWeylBound.CompactRealLaplace
