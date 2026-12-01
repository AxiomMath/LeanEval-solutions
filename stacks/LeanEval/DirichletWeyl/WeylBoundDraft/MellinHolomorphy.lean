module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ProductMellin
public import Mathlib.Analysis.Calculus.ParametricIntegral

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.MellinHolomorphy

open Complex Real MeasureTheory Set Filter ProductMellin
open scoped Topology

variable {d : ℕ}

/-- A genuine compactly supported Laplace integral can be differentiated at every complex
parameter; local domination is proved from compactness, not assumed. -/
theorem hasDerivAt_laplace {g p : Space d → ℂ} (hg : Continuous g)
    (hgc : HasCompactSupport g) (hp : Continuous p) (z : ℂ) :
    HasDerivAt (fun w : ℂ => ∫ x : Space d, g x*Complex.exp (w*p x))
      (∫ x : Space d, g x*p x*Complex.exp (z*p x)) z := by
  let F := fun (w : ℂ) (x : Space d) => g x*Complex.exp (w*p x)
  let F' := fun (w : ℂ) (x : Space d) => g x*p x*Complex.exp (w*p x)
  have hf (w : ℂ) : Continuous (F w) := hg.mul (Complex.continuous_exp.comp (continuous_const.mul hp))
  have hf' (w : ℂ) : Continuous (F' w) := (hg.mul hp).mul (Complex.continuous_exp.comp (continuous_const.mul hp))
  have hj : Continuous (fun v : ℂ × Space d => F' v.1 v.2) :=
    ((hg.comp continuous_snd).mul (hp.comp continuous_snd)).mul
      (Complex.continuous_exp.comp (continuous_fst.mul (hp.comp continuous_snd)))
  obtain ⟨C,hC⟩ := ((isCompact_closedBall z 1).prod hgc).exists_bound_of_continuousOn hj.continuousOn
  let B : Space d → ℝ := (tsupport g).indicator (fun _ => max C 0)
  have hB : Integrable B :=
    (integrableOn_const hgc.measure_lt_top.ne).integrable_indicator hgc.measurableSet
  have hdom : ∀ᵐ x : Space d, ∀ w ∈ Metric.ball z 1, ‖F' w x‖ ≤ B x := by
    filter_upwards [] with x w hw
    by_cases hx : x ∈ tsupport g
    · change ‖F' w x‖ ≤ (tsupport g).indicator (fun _ => max C 0) x
      rw [Set.indicator_of_mem hx]
      exact (hC (w,x) ⟨Metric.ball_subset_closedBall hw,hx⟩).trans (le_max_left _ _)
    · simp only [B,Set.indicator_of_notMem hx,F',image_eq_zero_of_notMem_tsupport hx,zero_mul,norm_zero,le_refl]
  have hd : ∀ᵐ x : Space d, ∀ w ∈ Metric.ball z 1,
      HasDerivAt (fun w => F w x) (F' w x) w := by
    filter_upwards [] with x w _
    have h := ((Complex.hasDerivAt_exp (w*p x)).comp w ((hasDerivAt_id w).mul_const (p x))).const_mul (g x)
    refine h.congr_deriv ?_
    simp only [F', id_eq, mul_one]
    ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z zero_lt_one) (Eventually.of_forall (fun w => (hf w).aestronglyMeasurable))
    ((hf z).integrable_of_hasCompactSupport hgc.mul_right) (hf' z).aestronglyMeasurable hdom hB hd).2

theorem differentiable_laplace {g p : Space d → ℂ} (hg : Continuous g)
    (hgc : HasCompactSupport g) (hp : Continuous p) :
    Differentiable ℂ (fun w : ℂ => ∫ x : Space d, g x*Complex.exp (w*p x)) :=
  fun w => (hasDerivAt_laplace hg hgc hp w).differentiableAt

/-- Actual logarithmic Mellin density, with the base point s retained. -/
def density (f : Space d → ℂ) (s : Fin d → ℂ) (u : Space d) : ℂ :=
  f (expPoint u)*Complex.exp (-∑ i, s i*(u i:ℂ))

def direction (v : Fin d → ℂ) (u : Space d) : ℂ := -∑ i, v i*(u i:ℂ)

theorem continuous_direction (v : Fin d → ℂ) : Continuous (direction v) :=
  (continuous_finsetSum _ (fun i _ => continuous_const.mul
    (Complex.ofRealCLM.continuous.comp (contDiff_coordinate i).continuous))).neg

theorem continuous_density {f : Space d → ℂ} (hf : Continuous f) (s : Fin d → ℂ) :
    Continuous (density f s) :=
  (hf.comp contDiff_expPoint.continuous).mul (Complex.continuous_exp.comp (continuous_direction s))

theorem compact_density {f : Space d → ℂ} {a b : Fin d → ℝ} (ha : ∀ i, 0 < a i)
    (hs : Function.support f ⊆ box a b) (s : Fin d → ℂ) : HasCompactSupport (density f s) := by
  have h := hasCompactSupport_logPullback ha hs (fun _ => 0)
  have h0 : logPullback f (fun _ => 0) = fun u => f (expPoint u) := by
    funext u
    simp [logPullback]
  rw [h0] at h
  exact h.mul_right

/-- Every affine complex line in the multi-parameter Mellin transform is an actual entire
Laplace integral. This retains the full Lebesgue Jacobian and positive-orthant definition. -/
theorem mellin_affine_eq (f : Space d → ℂ) (s v : Fin d → ℂ) (z : ℂ) :
    mellin f (fun i => s i+z*v i) =
      ∫ u : Space d, density f s u*Complex.exp (z*direction v u) := by
  rw [mellin_eq_logIntegral]
  apply integral_congr_ae
  filter_upwards [] with u
  unfold density direction
  have he : (-∑ i, (s i+z*v i)*(u i:ℂ)) =
      (-∑ i, s i*(u i:ℂ))+z*(-∑ i, v i*(u i:ℂ)) := by
    simp only [add_mul,Finset.sum_add_distrib,neg_add,mul_neg,Finset.mul_sum,mul_assoc]
  rw [he,Complex.exp_add]
  ring

theorem hasDerivAt_mellin_affine {f : Space d → ℂ} {a b : Fin d → ℝ}
    (hf : Continuous f) (ha : ∀ i, 0 < a i) (hs : Function.support f ⊆ box a b)
    (s v : Fin d → ℂ) (z : ℂ) :
    HasDerivAt (fun w : ℂ => mellin f (fun i => s i+w*v i))
      (∫ u : Space d, density f s u*direction v u*Complex.exp (z*direction v u)) z := by
  simp_rw [mellin_affine_eq]
  exact hasDerivAt_laplace (continuous_density hf s) (compact_density ha hs s) (continuous_direction v) z

theorem differentiable_mellin_affine {f : Space d → ℂ} {a b : Fin d → ℝ}
    (hf : Continuous f) (ha : ∀ i, 0 < a i) (hs : Function.support f ⊆ box a b)
    (s v : Fin d → ℂ) : Differentiable ℂ (fun z : ℂ => mellin f (fun i => s i+z*v i)) :=
  fun z => (hasDerivAt_mellin_affine hf ha hs s v z).differentiableAt

/-- In particular, every individual Mellin coordinate is entire with all others fixed. -/
theorem differentiable_mellin_update {f : Space d → ℂ} {a b : Fin d → ℝ}
    (hf : Continuous f) (ha : ∀ i, 0 < a i) (hs : Function.support f ⊆ box a b)
    (s : Fin d → ℂ) (i : Fin d) : Differentiable ℂ (fun z : ℂ => mellin f (Function.update s i z)) := by
  have h := differentiable_mellin_affine hf ha hs (Function.update s i 0) (Pi.single i 1)
  convert h using 1
  funext z
  congr 1
  funext j
  by_cases hji : j = i
  · subst j
    simp
  · simp [Function.update,hji]

end DirichletWeylBound.MellinHolomorphy
