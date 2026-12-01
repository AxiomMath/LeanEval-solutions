module
public import LeanEval.DirichletWeyl.WeylBoundDraft.UniversalKernelCutoffLimit
import LeanEval.DirichletWeyl.WeylBoundDraft.CoshPowerIntegrable

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.UniversalKernelCubicBound
open Real MeasureTheory Set
open scoped ComplexConjugate

/-- The spatial exponential moment needed for a summable modulus tail. -/
@[expose] def momentDensity (F : ℝ→ℂ) (r : ℝ) : ℝ := exp (-r)*‖F r‖

@[expose] def horizontal (u : ℝ) : ℝ := 1/(cosh u)^2

lemma horizontal_nonneg (u : ℝ) : 0≤horizontal u := by unfold horizontal; positivity

lemma integrable_horizontal : Integrable horizontal := by
  apply CoshPowerIntegrable.integrable.mono'
    ((continuous_const.div (Real.continuous_cosh.pow 2)
      (fun u => pow_ne_zero 2 (cosh_pos u).ne')).aestronglyMeasurable)
  filter_upwards [] with u
  change ‖horizontal u‖≤_
  rw [Real.norm_eq_abs,abs_of_nonneg (horizontal_nonneg u)]
  calc
    horizontal u = (cosh u)^(-2:ℝ) := by simp [horizontal]
    _ ≤ (cosh u)^(-3/2:ℝ) := Real.rpow_le_rpow_of_exponent_le (one_le_cosh u) (by norm_num)

lemma exp_height {X : ℝ} (hX : 0<X) (r u : ℝ) :
    exp (2*log X-r-2*log (cosh u))=X^2*exp (-r)/(cosh u)^2 := by
  rw [exp_sub,exp_sub,show 2*log X=log (X^2) by rw [log_pow];ring,
    show 2*log (cosh u)=log ((cosh u)^2) by rw [log_pow];ring,
    exp_log (sq_pos_of_pos hX),exp_log (sq_pos_of_pos (cosh_pos u)),exp_neg]
  ring

/-- The literal phase has norm one, so exponential logarithmic envelopes give X-cubed decay. -/
theorem norm_transform_le (F G : ℝ→ℂ) {CG X : ℝ} (hX : 0<X)
    (hG : ∀s,‖G s‖≤CG*exp s) (r u : ℝ) :
    ‖SinhExpChangeVariables.transform
      (CommonSeedUniversalKernel.integrand (LogSchwartzSeed.seed F) (LogSchwartzSeed.seed G) X) r u‖ ≤
      (CG*X^3)*momentDensity F r*horizontal u := by
  rw [UniversalLogKernelCoordinates.norm_transform F G hX]
  calc
    _ ≤ X*‖F r‖*(CG*exp (2*log X-r-2*log (cosh u))) :=
      mul_le_mul_of_nonneg_left (hG _) (mul_nonneg hX.le (norm_nonneg _))
    _ = _ := by rw [exp_height hX]; unfold momentDensity horizontal; ring

/-- Joint absolute integrability is proved from the true transformed kernel. -/
theorem integrable {F G : ℝ→ℂ} (hF : Measurable F) (hG : Measurable G)
    (hFm : Integrable (momentDensity F)) {CG X : ℝ} (_hCG : 0≤CG) (hX : 0<X)
    (hGb : ∀s,‖G s‖≤CG*exp s) :
    Integrable (Function.uncurry
      (CommonSeedUniversalKernel.integrand (LogSchwartzSeed.seed F) (LogSchwartzSeed.seed G) X))
      ((volume.restrict (Ioi (0:ℝ))).prod volume) := by
  let K := CommonSeedUniversalKernel.integrand (LogSchwartzSeed.seed F) (LogSchwartzSeed.seed G) X
  have hm := UniversalLogKernelCoordinates.measurable_transform hF hG X
  apply SinhExpChangeVariables.integrable_of_transform K
    (UniversalLogKernelCoordinates.measurable_integrand (LogSchwartzSeed.measurable hF)
      (LogSchwartzSeed.measurable hG) X).aestronglyMeasurable
  · intro r
    exact (integrable_horizontal.const_mul ((CG*X^3)*momentDensity F r)).mono'
      (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall (norm_transform_le F G hX hGb r))
  · exact ((hFm.mul_prod integrable_horizontal).const_mul (CG*X^3)).mono'
      hm.aestronglyMeasurable (Filter.Eventually.of_forall fun p => by
        simpa only [K,Function.uncurry,mul_assoc] using norm_transform_le F G hX hGb p.1 p.2)

/-- An explicit constant independent of the Bessel argument and every compact cutoff. -/
@[expose] def constant (F : ℝ→ℂ) (CG : ℝ) : ℝ :=
  CG*(∫r:ℝ,momentDensity F r)*(∫u:ℝ,horizontal u)

lemma constant_nonneg (F : ℝ→ℂ) {CG : ℝ} (hCG : 0≤CG) : 0≤constant F CG := by
  apply mul_nonneg (mul_nonneg hCG (integral_nonneg fun r => ?_))
    (integral_nonneg horizontal_nonneg)
  exact mul_nonneg (exp_pos _).le (norm_nonneg _)

lemma norm_iterated_le (K : ℝ→ℝ→ℂ) (F : ℝ→ℂ) (hFm : Integrable (momentDensity F))
    (B : ℝ) (hb : ∀r u,‖SinhExpChangeVariables.transform K r u‖≤
      B*momentDensity F r*horizontal u) :
    ‖∫y in Ioi (0:ℝ),∫v:ℝ,K y v‖≤
      B*(∫r:ℝ,momentDensity F r)*(∫u:ℝ,horizontal u) := by
  rw [←SinhExpChangeVariables.integral_transform K]
  have hi : Integrable (fun r:ℝ => B*momentDensity F r*(∫u:ℝ,horizontal u)) :=
    (hFm.const_mul B).mul_const _
  have hb' (r : ℝ) : ‖∫u:ℝ,SinhExpChangeVariables.transform K r u‖≤
      B*momentDensity F r*(∫u:ℝ,horizontal u) := by
    simpa only [integral_const_mul] using norm_integral_le_of_norm_le
      (integrable_horizontal.const_mul (B*momentDensity F r))
      (Filter.Eventually.of_forall (hb r))
  simpa only [integral_mul_const,integral_const_mul] using
    norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall hb')

/-- The original oscillatory universal value has genuine cubic small-argument decay. -/
theorem norm_value_le (F G : ℝ→ℂ) (hFm : Integrable (momentDensity F)) {CG X : ℝ}
    (hX : 0<X) (hG : ∀s,‖G s‖≤CG*exp s) :
    ‖CommonSeedUniversalKernel.value (LogSchwartzSeed.seed F) (LogSchwartzSeed.seed G) X‖≤
      constant F CG*X^3 := by
  apply (norm_iterated_le _ F hFm (CG*X^3) (norm_transform_le F G hX hG)).trans_eq
  unfold constant
  ring

/-- The actual compact approximants inherit the identical majorant uniformly in their index. -/
theorem norm_cutoff_le (F G : ℝ→ℂ) (hFm : Integrable (momentDensity F)) {CG X : ℝ}
    (hX : 0<X) (hG : ∀s,‖G s‖≤CG*exp s) (k : ℕ) :
    ‖CommonSeedUniversalKernel.value
      (PositiveSeedApproximation.approximation k (LogSchwartzSeed.seed F))
      (PositiveSeedApproximation.approximation k (LogSchwartzSeed.seed G)) X‖≤constant F CG*X^3 := by
  apply (norm_iterated_le _ F hFm (CG*X^3) ?_).trans_eq
  · unfold constant
    ring
  · intro r u
    apply le_trans ?_ (norm_transform_le F G hX hG r u)
    simp only [SinhExpChangeVariables.transform,norm_smul]
    exact mul_le_mul_of_nonneg_left (UniversalKernelCutoffLimit.norm_le k
      (LogSchwartzSeed.seed F) (LogSchwartzSeed.seed G) X (exp r) (exp r*sinh u)) (norm_nonneg _)

end DirichletWeylBound.UniversalKernelCubicBound
