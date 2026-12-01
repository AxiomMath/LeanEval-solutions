module
public import LeanEval.DirichletWeyl.WeylBoundDraft.MixedKernelCutoffLimit
public import LeanEval.DirichletWeyl.WeylBoundDraft.CommonSeedMinusKernel

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.MinusKernelCutoffLimit
open Real MeasureTheory Set Filter
open scoped Topology ComplexConjugate

lemma measurable_integrand {φ ψ : ℝ → ℂ} (hφ : Measurable φ) (hψ : Measurable ψ) (X : ℝ) :
    Measurable (Function.uncurry (CommonSeedMinusKernel.integrand φ ψ X)) := by
  unfold Function.uncurry CommonSeedMinusKernel.integrand
  fun_prop

/-- The two actual signed phases have the same unit norm, with identical spatial amplitudes. -/
lemma norm_integrand_eq (φ ψ : ℝ → ℂ) (X y v : ℝ) :
    ‖CommonSeedMinusKernel.integrand φ ψ X y v‖ =
      ‖CommonSeedUniversalKernel.integrand φ ψ X y v‖ := by
  rw [UniversalLogKernelCoordinates.norm_integrand]
  have he : ‖Complex.exp (2*Real.pi*Complex.I*(((-v+X^2*v/(v^2+y^2)):ℝ):ℂ))‖ = 1 := by
    rw [show 2*Real.pi*Complex.I*(((-v+X^2*v/(v^2+y^2)):ℝ):ℂ) =
      ((2*Real.pi*(-v+X^2*v/(v^2+y^2)):ℝ):ℂ)*Complex.I by push_cast; ring]
    rw [Complex.norm_exp]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
      Complex.I_im,mul_zero,zero_mul,sub_zero,Real.exp_zero]
  simp only [CommonSeedMinusKernel.integrand,norm_div,norm_mul,RCLike.norm_conj,he,
    one_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

lemma integrable {F G : ℝ → ℂ} (hF : Measurable F) (hG : Measurable G)
    (hFm : Integrable (UniversalKernelCubicBound.momentDensity F)) {CG X : ℝ}
    (hCG : 0 ≤ CG) (hX : 0 < X) (hGb : ∀ s, ‖G s‖ ≤ CG * exp s) :
    Integrable (Function.uncurry (CommonSeedMinusKernel.integrand
      (LogSchwartzSeed.seed F) (LogSchwartzSeed.seed G) X))
      ((volume.restrict (Ioi (0:ℝ))).prod volume) := by
  apply (UniversalKernelCubicBound.integrable hF hG hFm hCG hX hGb).norm.mono'
    (measurable_integrand (LogSchwartzSeed.measurable hF) (LogSchwartzSeed.measurable hG) X).aestronglyMeasurable
  exact Eventually.of_forall fun z => (norm_integrand_eq _ _ X z.1 z.2).le

/-- The actual opposite universal kernel has the same genuine cubic modulus majorant. -/
lemma norm_value_original_le (F G : ℝ → ℂ) (hFm : Integrable (UniversalKernelCubicBound.momentDensity F))
    {CG X : ℝ} (hX : 0 < X) (hG : ∀ s, ‖G s‖ ≤ CG * exp s) :
    ‖CommonSeedMinusKernel.value (LogSchwartzSeed.seed F) (LogSchwartzSeed.seed G) X‖ ≤
      UniversalKernelCubicBound.constant F CG * X^3 := by
  apply (UniversalKernelCubicBound.norm_iterated_le _ F hFm (CG*X^3) ?_).trans_eq
  · unfold UniversalKernelCubicBound.constant
    ring
  · intro r u
    simpa only [SinhExpChangeVariables.transform,norm_smul,norm_integrand_eq] using
      UniversalKernelCubicBound.norm_transform_le F G hX hG r u

lemma integrand_factor (k l : ℕ) (φ ψ : ℝ→ℂ) (X y v : ℝ) :
    CommonSeedMinusKernel.integrand (PositiveSeedApproximation.approximation k φ)
      (PositiveSeedApproximation.approximation l ψ) X y v =
      ((PositiveHeightCutoff.cutoff k y * PositiveHeightCutoff.cutoff l (X^2*y/(v^2+y^2)) : ℝ):ℂ) *
        CommonSeedMinusKernel.integrand φ ψ X y v := by
  simp only [CommonSeedMinusKernel.integrand,PositiveSeedApproximation.eq_mul,
    map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
  ring

lemma norm_le (k l : ℕ) (φ ψ : ℝ→ℂ) (X y v : ℝ) :
    ‖CommonSeedMinusKernel.integrand (PositiveSeedApproximation.approximation k φ)
      (PositiveSeedApproximation.approximation l ψ) X y v‖≤
      ‖CommonSeedMinusKernel.integrand φ ψ X y v‖ := by
  rw [integrand_factor,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (MixedKernelCutoffLimit.factor_mem k l y (X^2*y/(v^2+y^2))).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (MixedKernelCutoffLimit.factor_mem k l y _).2

lemma eventually_eq (φ ψ : ℝ→ℂ) {X y : ℝ} (hX : 0<X) (hy : 0<y) (v : ℝ) :
    ∀ᶠ p : ℕ×ℕ in atTop, CommonSeedMinusKernel.integrand
      (PositiveSeedApproximation.approximation p.1 φ) (PositiveSeedApproximation.approximation p.2 ψ) X y v =
      CommonSeedMinusKernel.integrand φ ψ X y v := by
  have hz : 0<X^2*y/(v^2+y^2) := div_pos (mul_pos (sq_pos_of_pos hX) hy)
    (add_pos_of_nonneg_of_pos (sq_nonneg v) (sq_pos_of_pos hy))
  filter_upwards [MixedKernelCutoffLimit.tendsto_fst_atTop.eventually (PositiveSeedApproximation.eventually_eq φ hy),
    MixedKernelCutoffLimit.tendsto_snd_atTop.eventually (PositiveSeedApproximation.eventually_eq ψ hz)] with p hk hl
  simp only [CommonSeedMinusKernel.integrand,hk,hl]

/-- Absolute integrability for independently chosen spatial cutoffs. -/
theorem integrable_approximation {φ ψ : ℝ→ℂ} (hφ : Measurable φ) (hψ : Measurable ψ) (X : ℝ)
    (hi : Integrable (Function.uncurry (CommonSeedMinusKernel.integrand φ ψ X))
      ((volume.restrict (Ioi (0:ℝ))).prod volume)) (k l : ℕ) :
    Integrable (Function.uncurry (CommonSeedMinusKernel.integrand
      (PositiveSeedApproximation.approximation k φ) (PositiveSeedApproximation.approximation l ψ) X))
      ((volume.restrict (Ioi (0:ℝ))).prod volume) := by
  exact hi.norm.mono' (measurable_integrand
    (UniversalKernelCutoffLimit.measurable_approximation hφ k)
    (UniversalKernelCutoffLimit.measurable_approximation hψ l) X).aestronglyMeasurable
    (Eventually.of_forall fun p => norm_le k l φ ψ X p.1 p.2)

/-- The genuine mixed kernel converges on the product directed set of two independent cutoffs. -/
theorem tendsto_value {φ ψ : ℝ→ℂ} (hφ : Measurable φ) (hψ : Measurable ψ) {X : ℝ} (hX : 0<X)
    (hi : Integrable (Function.uncurry (CommonSeedMinusKernel.integrand φ ψ X))
      ((volume.restrict (Ioi (0:ℝ))).prod volume)) :
    Tendsto (fun p : ℕ×ℕ => CommonSeedMinusKernel.value
      (PositiveSeedApproximation.approximation p.1 φ) (PositiveSeedApproximation.approximation p.2 ψ) X)
      atTop (𝓝 (CommonSeedMinusKernel.value φ ψ X)) := by
  have hm (p : ℕ×ℕ) := (integrable_approximation hφ hψ X hi p.1 p.2).aestronglyMeasurable
  have hb (p : ℕ×ℕ) : ∀ᵐ z : ℝ×ℝ ∂((volume.restrict (Ioi (0:ℝ))).prod volume),
      ‖CommonSeedMinusKernel.integrand (PositiveSeedApproximation.approximation p.1 φ)
        (PositiveSeedApproximation.approximation p.2 ψ) X z.1 z.2‖≤
        ‖CommonSeedMinusKernel.integrand φ ψ X z.1 z.2‖ :=
    Eventually.of_forall fun z => norm_le p.1 p.2 φ ψ X z.1 z.2
  have ht : ∀ᵐ z : ℝ×ℝ ∂((volume.restrict (Ioi (0:ℝ))).prod volume),
      Tendsto (fun p : ℕ×ℕ => CommonSeedMinusKernel.integrand
        (PositiveSeedApproximation.approximation p.1 φ) (PositiveSeedApproximation.approximation p.2 ψ) X z.1 z.2)
        atTop (𝓝 (CommonSeedMinusKernel.integrand φ ψ X z.1 z.2)) := by
    filter_upwards [UniversalKernelCutoffLimit.ae_positive] with z hz
    apply tendsto_const_nhds.congr'
    exact (eventually_eq φ ψ hX hz z.2).mono fun _ h => h.symm
  have h := tendsto_integral_filter_of_dominated_convergence
    (fun z : ℝ×ℝ => ‖CommonSeedMinusKernel.integrand φ ψ X z.1 z.2‖)
    (Eventually.of_forall hm) (Eventually.of_forall hb) hi.norm ht
  have he (p : ℕ×ℕ) : (∫z : ℝ×ℝ, Function.uncurry (CommonSeedMinusKernel.integrand
      (PositiveSeedApproximation.approximation p.1 φ) (PositiveSeedApproximation.approximation p.2 ψ) X) z
      ∂((volume.restrict (Ioi (0:ℝ))).prod volume)) =
      CommonSeedMinusKernel.value (PositiveSeedApproximation.approximation p.1 φ)
        (PositiveSeedApproximation.approximation p.2 ψ) X :=
    integral_prod _ (integrable_approximation hφ hψ X hi p.1 p.2)
  have he0 : (∫z : ℝ×ℝ, CommonSeedMinusKernel.integrand φ ψ X z.1 z.2
      ∂((volume.restrict (Ioi (0:ℝ))).prod volume))=CommonSeedMinusKernel.value φ ψ X :=
    integral_prod _ hi
  simpa only [he,he0] using h

/-- The cubic majorant is uniform in both independent cutoffs. -/
theorem norm_value_le (F G : ℝ→ℂ) (hFm : Integrable (UniversalKernelCubicBound.momentDensity F)) {CG X : ℝ}
    (hX : 0<X) (hG : ∀s,‖G s‖≤CG*exp s) (k l : ℕ) :
    ‖CommonSeedMinusKernel.value
      (PositiveSeedApproximation.approximation k (LogSchwartzSeed.seed F))
      (PositiveSeedApproximation.approximation l (LogSchwartzSeed.seed G)) X‖≤
      UniversalKernelCubicBound.constant F CG*X^3 := by
  apply (UniversalKernelCubicBound.norm_iterated_le _ F hFm (CG*X^3) ?_).trans_eq
  · unfold UniversalKernelCubicBound.constant
    ring
  · intro r u
    apply le_trans ?_ (UniversalKernelCubicBound.norm_transform_le F G hX hG r u)
    simp only [SinhExpChangeVariables.transform,norm_smul,norm_integrand_eq]
    exact mul_le_mul_of_nonneg_left (MixedKernelCutoffLimit.norm_le k l
      (LogSchwartzSeed.seed F) (LogSchwartzSeed.seed G) X (exp r) (exp r*sinh u)) (norm_nonneg _)

end DirichletWeylBound.MinusKernelCutoffLimit
