module

public import LeanEval.DirichletWeyl.WeylBoundDraft.MacdonaldKernelBounds
public import LeanEval.DirichletWeyl.WeylBoundDraft.KLIntegrableForward

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.MacdonaldConvolution
open Complex MeasureTheory Set MacdonaldProductCoordinates MacdonaldKernelBounds
open KLHilbertMeasures PositiveWeightedL2Core

/-- Actual spatial Macdonald convolution, retaining the factor one half. -/
def value (g : core) (d : ℝ) (a : Positive) : ℂ :=
  (1/2:ℂ)*∫ b : Positive, (weight a b d:ℂ)*g.val b ∂spatial

lemma integrable_core (g : core) : Integrable g.val spatial :=
  (continuous g).integrable_of_hasCompactSupport (compact g)

lemma continuous_weight (d : ℝ) : Continuous (fun w : Positive×Positive => weight w.1 w.2 d) := by
  unfold weight
  fun_prop (disch := intro x; first | exact ne_of_gt x.1.property | exact ne_of_gt x.2.property)

lemma integrable_section (g : core) {d : ℝ} (hd : 0<d) (a : Positive) :
    Integrable (fun b : Positive => (weight a b d:ℂ)*g.val b) spatial := by
  have hm : Measurable (fun b : Positive => (weight a b d:ℂ)*g.val b) := by
    exact (Complex.measurable_ofReal.comp ((continuous_weight d).measurable.comp
      (f := fun b : Positive => (a,b)) (by fun_prop))).mul (continuous g).measurable
  apply (integrable_core g).norm.mono' hm.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro b
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos _ _ _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (weight_le_one a.property b.property hd)

lemma continuous_value (g : core) {d : ℝ} (hd : 0<d) : Continuous (value g d) := by
  apply continuous_const.mul
  apply continuous_iff_continuousAt.mpr
  intro a
  apply continuousAt_of_dominated (bound := fun b : Positive => ‖g.val b‖)
  · exact Filter.Eventually.of_forall (fun a => (integrable_section g hd a).aestronglyMeasurable)
  · apply Filter.Eventually.of_forall
    intro x
    apply Filter.Eventually.of_forall
    intro b
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos _ _ _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (weight_le_one x.property b.property hd)
  · exact (integrable_core g).norm
  · apply Filter.Eventually.of_forall
    intro b
    exact ((Complex.continuous_ofReal.comp ((continuous_weight d).comp
      (f := fun a : Positive => (a,b)) (by fun_prop))).mul continuous_const).continuousAt

lemma norm_value_le (g : core) {d : ℝ} (hd : 0<d) (a : Positive) :
    ‖value g d a‖≤(1/2:ℝ)*(∫b : Positive,‖g.val b‖ ∂spatial) := by
  rw [value,norm_mul]
  norm_num only [norm_div,norm_one,Complex.norm_ofNat]
  apply mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans _) (by norm_num)
  apply integral_mono_ae (integrable_section g hd a).norm (integrable_core g).norm
  apply Filter.Eventually.of_forall
  intro b
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos _ _ _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (weight_le_one a.property b.property hd)

/-- The true Schur estimate proves joint absolute integrability. -/
lemma integrable_joint (g : core) {d : ℝ} (hd : 0<d) :
    Integrable (fun w : Positive×Positive => (weight w.1 w.2 d:ℂ)*g.val w.2)
      (spatial.prod spatial) := by
  have hm : Measurable (fun w : Positive×Positive => (weight w.1 w.2 d:ℂ)*g.val w.2) :=
    (Complex.measurable_ofReal.comp (continuous_weight d).measurable).mul
      ((continuous g).measurable.comp measurable_snd)
  apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
  constructor
  · exact Filter.Eventually.of_forall (fun b =>
      ((integrable_spatial_row b hd).ofReal).mul_const (g.val b))
  · have hn : Measurable (fun b : Positive => ∫a : Positive,
        ‖(weight a b d:ℂ)*g.val b‖ ∂spatial) :=
      hm.norm.stronglyMeasurable.integral_prod_left'.measurable
    apply ((integrable_core g).norm.const_mul (2*‖BesselK.K 0 d‖)).mono' hn.aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro b
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos _ _ _),
      integral_mul_const]
    exact mul_le_mul_of_nonneg_right (integral_spatial_row_le b hd) (norm_nonneg _)

lemma integrable_value (g : core) {d : ℝ} (hd : 0<d) : Integrable (value g d) spatial :=
  (integrable_joint g hd).integral_prod_left.const_mul _

/-- L¹ plus the uniform pointwise bound gives genuine spatial L² membership. -/
lemma memLp_value (g : core) {d : ℝ} (hd : 0<d) : MemLp (value g d) 2 spatial := by
  apply (memLp_two_iff_integrable_sq_norm (continuous_value g hd).aestronglyMeasurable).mpr
  apply ((integrable_value g hd).norm.const_mul
    ((1/2:ℝ)*(∫b : Positive,‖g.val b‖ ∂spatial))).mono' ((continuous_value g hd).norm.pow 2).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro a
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),pow_two]
  exact mul_le_mul_of_nonneg_right (norm_value_le g hd a) (norm_nonneg _)

end DirichletWeylBound.MacdonaldConvolution
