module
public import LeanEval.DirichletWeyl.WeylBoundDraft.UniversalKernelCubicBound

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.MixedKernelCutoffLimit
open Real MeasureTheory Set Filter
open scoped Topology ComplexConjugate

lemma tendsto_fst_atTop : Tendsto (Prod.fst : ℕ×ℕ→ℕ) atTop atTop := by
  rw [← prod_atTop_atTop_eq]
  exact tendsto_fst

lemma tendsto_snd_atTop : Tendsto (Prod.snd : ℕ×ℕ→ℕ) atTop atTop := by
  rw [← prod_atTop_atTop_eq]
  exact tendsto_snd

lemma integrand_factor (k l : ℕ) (φ ψ : ℝ→ℂ) (X y v : ℝ) :
    CommonSeedUniversalKernel.integrand (PositiveSeedApproximation.approximation k φ)
      (PositiveSeedApproximation.approximation l ψ) X y v =
      ((PositiveHeightCutoff.cutoff k y * PositiveHeightCutoff.cutoff l (X^2*y/(v^2+y^2)) : ℝ):ℂ) *
        CommonSeedUniversalKernel.integrand φ ψ X y v := by
  simp only [CommonSeedUniversalKernel.integrand,PositiveSeedApproximation.eq_mul,
    map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
  ring

lemma factor_mem (k l : ℕ) (y z : ℝ) :
    0≤PositiveHeightCutoff.cutoff k y*PositiveHeightCutoff.cutoff l z ∧
      PositiveHeightCutoff.cutoff k y*PositiveHeightCutoff.cutoff l z≤1 := by
  constructor
  · exact mul_nonneg (PositiveHeightCutoff.cutoff_nonneg _ _) (PositiveHeightCutoff.cutoff_nonneg _ _)
  · exact (mul_le_of_le_one_left (PositiveHeightCutoff.cutoff_nonneg l z)
      (PositiveHeightCutoff.cutoff_le_one k y)).trans (PositiveHeightCutoff.cutoff_le_one l z)

lemma norm_le (k l : ℕ) (φ ψ : ℝ→ℂ) (X y v : ℝ) :
    ‖CommonSeedUniversalKernel.integrand (PositiveSeedApproximation.approximation k φ)
      (PositiveSeedApproximation.approximation l ψ) X y v‖≤
      ‖CommonSeedUniversalKernel.integrand φ ψ X y v‖ := by
  rw [integrand_factor,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (factor_mem k l y (X^2*y/(v^2+y^2))).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (factor_mem k l y _).2

lemma eventually_eq (φ ψ : ℝ→ℂ) {X y : ℝ} (hX : 0<X) (hy : 0<y) (v : ℝ) :
    ∀ᶠ p : ℕ×ℕ in atTop, CommonSeedUniversalKernel.integrand
      (PositiveSeedApproximation.approximation p.1 φ) (PositiveSeedApproximation.approximation p.2 ψ) X y v =
      CommonSeedUniversalKernel.integrand φ ψ X y v := by
  have hz : 0<X^2*y/(v^2+y^2) := div_pos (mul_pos (sq_pos_of_pos hX) hy)
    (add_pos_of_nonneg_of_pos (sq_nonneg v) (sq_pos_of_pos hy))
  filter_upwards [tendsto_fst_atTop.eventually (PositiveSeedApproximation.eventually_eq φ hy),
    tendsto_snd_atTop.eventually (PositiveSeedApproximation.eventually_eq ψ hz)] with p hk hl
  simp only [CommonSeedUniversalKernel.integrand,hk,hl]

/-- Absolute integrability for independently chosen spatial cutoffs. -/
theorem integrable_approximation {φ ψ : ℝ→ℂ} (hφ : Measurable φ) (hψ : Measurable ψ) (X : ℝ)
    (hi : Integrable (Function.uncurry (CommonSeedUniversalKernel.integrand φ ψ X))
      ((volume.restrict (Ioi (0:ℝ))).prod volume)) (k l : ℕ) :
    Integrable (Function.uncurry (CommonSeedUniversalKernel.integrand
      (PositiveSeedApproximation.approximation k φ) (PositiveSeedApproximation.approximation l ψ) X))
      ((volume.restrict (Ioi (0:ℝ))).prod volume) := by
  exact hi.norm.mono' (UniversalLogKernelCoordinates.measurable_integrand
    (UniversalKernelCutoffLimit.measurable_approximation hφ k)
    (UniversalKernelCutoffLimit.measurable_approximation hψ l) X).aestronglyMeasurable
    (Eventually.of_forall fun p => norm_le k l φ ψ X p.1 p.2)

/-- The genuine mixed kernel converges on the product directed set of two independent cutoffs. -/
theorem tendsto_value {φ ψ : ℝ→ℂ} (hφ : Measurable φ) (hψ : Measurable ψ) {X : ℝ} (hX : 0<X)
    (hi : Integrable (Function.uncurry (CommonSeedUniversalKernel.integrand φ ψ X))
      ((volume.restrict (Ioi (0:ℝ))).prod volume)) :
    Tendsto (fun p : ℕ×ℕ => CommonSeedUniversalKernel.value
      (PositiveSeedApproximation.approximation p.1 φ) (PositiveSeedApproximation.approximation p.2 ψ) X)
      atTop (𝓝 (CommonSeedUniversalKernel.value φ ψ X)) := by
  have hm (p : ℕ×ℕ) := (integrable_approximation hφ hψ X hi p.1 p.2).aestronglyMeasurable
  have hb (p : ℕ×ℕ) : ∀ᵐ z : ℝ×ℝ ∂((volume.restrict (Ioi (0:ℝ))).prod volume),
      ‖CommonSeedUniversalKernel.integrand (PositiveSeedApproximation.approximation p.1 φ)
        (PositiveSeedApproximation.approximation p.2 ψ) X z.1 z.2‖≤
        ‖CommonSeedUniversalKernel.integrand φ ψ X z.1 z.2‖ :=
    Eventually.of_forall fun z => norm_le p.1 p.2 φ ψ X z.1 z.2
  have ht : ∀ᵐ z : ℝ×ℝ ∂((volume.restrict (Ioi (0:ℝ))).prod volume),
      Tendsto (fun p : ℕ×ℕ => CommonSeedUniversalKernel.integrand
        (PositiveSeedApproximation.approximation p.1 φ) (PositiveSeedApproximation.approximation p.2 ψ) X z.1 z.2)
        atTop (𝓝 (CommonSeedUniversalKernel.integrand φ ψ X z.1 z.2)) := by
    filter_upwards [UniversalKernelCutoffLimit.ae_positive] with z hz
    apply tendsto_const_nhds.congr'
    exact (eventually_eq φ ψ hX hz z.2).mono fun _ h => h.symm
  have h := tendsto_integral_filter_of_dominated_convergence
    (fun z : ℝ×ℝ => ‖CommonSeedUniversalKernel.integrand φ ψ X z.1 z.2‖)
    (Eventually.of_forall hm) (Eventually.of_forall hb) hi.norm ht
  have he (p : ℕ×ℕ) : (∫z : ℝ×ℝ, Function.uncurry (CommonSeedUniversalKernel.integrand
      (PositiveSeedApproximation.approximation p.1 φ) (PositiveSeedApproximation.approximation p.2 ψ) X) z
      ∂((volume.restrict (Ioi (0:ℝ))).prod volume)) =
      CommonSeedUniversalKernel.value (PositiveSeedApproximation.approximation p.1 φ)
        (PositiveSeedApproximation.approximation p.2 ψ) X :=
    integral_prod _ (integrable_approximation hφ hψ X hi p.1 p.2)
  have he0 : (∫z : ℝ×ℝ, CommonSeedUniversalKernel.integrand φ ψ X z.1 z.2
      ∂((volume.restrict (Ioi (0:ℝ))).prod volume))=CommonSeedUniversalKernel.value φ ψ X :=
    integral_prod _ hi
  simpa only [he,he0] using h

/-- The cubic majorant is uniform in both independent cutoffs. -/
theorem norm_value_le (F G : ℝ→ℂ) (hFm : Integrable (UniversalKernelCubicBound.momentDensity F)) {CG X : ℝ}
    (hX : 0<X) (hG : ∀s,‖G s‖≤CG*exp s) (k l : ℕ) :
    ‖CommonSeedUniversalKernel.value
      (PositiveSeedApproximation.approximation k (LogSchwartzSeed.seed F))
      (PositiveSeedApproximation.approximation l (LogSchwartzSeed.seed G)) X‖≤
      UniversalKernelCubicBound.constant F CG*X^3 := by
  apply (UniversalKernelCubicBound.norm_iterated_le _ F hFm (CG*X^3) ?_).trans_eq
  · unfold UniversalKernelCubicBound.constant
    ring
  · intro r u
    apply le_trans ?_ (UniversalKernelCubicBound.norm_transform_le F G hX hG r u)
    simp only [SinhExpChangeVariables.transform,norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_le k l
      (LogSchwartzSeed.seed F) (LogSchwartzSeed.seed G) X (exp r) (exp r*sinh u)) (norm_nonneg _)

end DirichletWeylBound.MixedKernelCutoffLimit
