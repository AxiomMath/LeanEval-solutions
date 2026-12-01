module

public import LeanEval.DirichletWeyl.WeylBoundDraft.MacdonaldConvolution
public import LeanEval.DirichletWeyl.WeylBoundDraft.MacdonaldSpatialProduct

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.MacdonaldConvolutionForward
open Complex MeasureTheory Set MacdonaldProductCoordinates MacdonaldKernelBounds MacdonaldConvolution
open KLHilbertMeasures PositiveWeightedL2Core

/-- The genuine zero-order Macdonald formula controls the mixed K-majorant. -/
lemma integrable_majorant_joint (g : core) {d : ℝ} (hd : 0<d) :
    Integrable (fun w : Positive×Positive => weight w.1 w.2 d*‖g.val w.2‖*‖BesselK.K 0 w.1‖)
      (spatial.prod spatial) := by
  have hm : Measurable (fun w : Positive×Positive =>
      weight w.1 w.2 d*‖g.val w.2‖*‖BesselK.K 0 w.1‖) :=
    (((continuous_weight d).measurable.mul ((continuous g).norm.measurable.comp measurable_snd)).mul
      (KLCompactForward.continuous_K_zero.norm.measurable.comp measurable_fst))
  apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
  constructor
  · apply Filter.Eventually.of_forall
    intro b
    convert (MacdonaldSpatialProduct.integrable_norm_zero b hd).mul_const ‖g.val b‖ using 1
    funext a
    ring
  · have he (b : Positive) : (∫a : Positive,‖weight a b d*‖g.val b‖*‖BesselK.K 0 a‖‖ ∂spatial)=
        (2*‖BesselK.K 0 d‖)*(‖g.val b‖*‖BesselK.K 0 b‖) := by
      simp only [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg
        (mul_nonneg (weight_pos _ _ _).le (norm_nonneg _)) (norm_nonneg _))]
      simp_rw [show ∀a : Positive,weight a b d*‖g.val b‖*‖BesselK.K 0 a‖=
        (weight a b d*‖BesselK.K 0 a‖)*‖g.val b‖ from fun _ => by ring]
      rw [integral_mul_const,MacdonaldSpatialProduct.integral_norm_zero b hd]
      ring
    simpa only [he] using (KLCompactForward.integrable_majorant g).const_mul (2*‖BesselK.K 0 d‖)

lemma integrable_joint (g : core) {d : ℝ} (hd : 0<d) (t : ℝ) :
    Integrable (fun w : Positive×Positive =>
      ((weight w.1 w.2 d:ℂ)*g.val w.2)*BesselK.K (I*t) w.1) (spatial.prod spatial) := by
  have hK : Measurable (fun w : Positive×Positive => BesselK.K (I*t) w.1) :=
    KLSpatialKernel.measurable_K.comp (f := fun w : Positive×Positive => (t,(w.1:ℝ))) (by fun_prop)
  have hm := ((Complex.measurable_ofReal.comp (continuous_weight d).measurable).mul
    ((continuous g).measurable.comp measurable_snd)).mul hK
  apply (integrable_majorant_joint g hd).mono' hm.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro w
  change ‖((weight w.1 w.2 d:ℂ)*g.val w.2)*BesselK.K (I*t) w.1‖≤
    weight w.1 w.2 d*‖g.val w.2‖*‖BesselK.K 0 w.1‖
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos _ _ _)]
  exact mul_le_mul_of_nonneg_left (KLSpatialKernel.norm_K_le_zero t w.1.property)
    (mul_nonneg (weight_pos _ _ _).le (norm_nonneg _))

lemma integrable_majorant (g : core) {d : ℝ} (hd : 0<d) :
    Integrable (fun a : Positive => ‖value g d a‖*‖BesselK.K 0 a‖) spatial := by
  have hi := (integrable_majorant_joint g hd).integral_prod_left.const_mul (1/2:ℝ)
  apply hi.mono' (((continuous_value g hd).norm.mul KLCompactForward.continuous_K_zero.norm).aestronglyMeasurable)
  apply Filter.Eventually.of_forall
  intro a
  change ‖‖value g d a‖*‖BesselK.K 0 a‖‖≤
    (1/2:ℝ)*(∫b : Positive,weight a b d*‖g.val b‖*‖BesselK.K 0 a‖ ∂spatial)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  rw [value,norm_mul]
  norm_num only [norm_div,norm_one,Complex.norm_ofNat]
  simp only [integral_mul_const,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos _ _ _)] using
    norm_integral_le_integral_norm (fun b : Positive => (weight a b d:ℂ)*g.val b)

/-- Actual forward transform of actual Macdonald convolution, by absolutely convergent Fubini. -/
theorem raw_value (g : core) {d : ℝ} (hd : 0<d) (t : ℝ) :
    KLIntegrableForward.raw (value g d) t=
      BesselK.K (I*t) d*KLIntegrableForward.raw g.val t := by
  have hs := integral_integral_swap (f := fun (a b : Positive) =>
    ((weight a b d:ℂ)*g.val b)*BesselK.K (I*t) a) (integrable_joint g hd t)
  calc
    _=(1/2:ℂ)*∫a : Positive,∫b : Positive,
        ((weight a b d:ℂ)*g.val b)*BesselK.K (I*t) a ∂spatial ∂spatial := by
      simp only [KLIntegrableForward.raw,value,integral_mul_const]
      simp_rw [mul_assoc]
      rw [integral_const_mul]
    _=(1/2:ℂ)*∫b : Positive,∫a : Positive,
        ((weight a b d:ℂ)*g.val b)*BesselK.K (I*t) a ∂spatial ∂spatial := by rw [hs]
    _=(1/2:ℂ)*∫b : Positive, (2*(BesselK.K (I*t) b*BesselK.K (I*t) d))*g.val b ∂spatial := by
      congr 1
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro b
      simp_rw [show ∀a : Positive,((weight a b d:ℂ)*g.val b)*BesselK.K (I*t) a=
        ((weight a b d:ℂ)*BesselK.K (I*t) a)*g.val b from fun _ => by ring]
      rw [integral_mul_const,MacdonaldSpatialProduct.integral b hd t]
    _=_ := by
      simp_rw [show ∀b : Positive,(2*(BesselK.K (I*t) b*BesselK.K (I*t) d))*g.val b=
        (2*BesselK.K (I*t) d)*(g.val b*BesselK.K (I*t) b) from fun _ => by ring]
      rw [integral_const_mul,KLIntegrableForward.raw]
      ring

/-- Actual L² spatial representative. -/
def vector (g : core) {d : ℝ} (hd : 0<d) : Hspace := (memLp_value g hd).toLp (value g d)

lemma vector_ae (g : core) {d : ℝ} (hd : 0<d) :
    (vector g hd : Positive → ℂ)=ᵐ[spatial] value g d := (memLp_value g hd).coeFn_toLp

/-- The true Hilbert adjoint equals multiplication by the actual K function. -/
theorem forward_vector (g : core) {d : ℝ} (hd : 0<d) :
    (KLHilbertIsometry.forward (vector g hd) : Positive → ℂ)=ᵐ[spectral]
      (fun t : Positive => BesselK.K (I*(t:ℝ)) d*KLIntegrableForward.raw g.val t) := by
  filter_upwards [KLIntegrableForward.forward_ae (continuous_value g hd)
    (integrable_majorant g hd) (vector g hd) (vector_ae g hd)] with t ht
  exact ht.trans (raw_value g hd t)

end DirichletWeylBound.MacdonaldConvolutionForward
