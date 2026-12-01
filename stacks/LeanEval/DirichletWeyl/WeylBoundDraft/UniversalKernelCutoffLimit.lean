module
public import LeanEval.DirichletWeyl.WeylBoundDraft.UniversalLogKernelCoordinates
public import LeanEval.DirichletWeyl.WeylBoundDraft.PositiveSeedApproximation

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.UniversalKernelCutoffLimit
open MeasureTheory Set Filter
open scoped Topology ComplexConjugate SchwartzMap

lemma measurable_approximation {φ : ℝ→ℂ} (hφ : Measurable φ) (k : ℕ) :
    Measurable (PositiveSeedApproximation.approximation k φ) := by
  simp_rw [show PositiveSeedApproximation.approximation k φ =
    (fun y => (PositiveHeightCutoff.cutoff k y:ℂ)*φ y) by
      funext y; exact PositiveSeedApproximation.eq_mul k φ y]
  exact (Complex.continuous_ofReal.measurable.comp
    (PositiveHeightCutoff.continuous_cutoff k).measurable).mul hφ

/-- The two literal cutoffs multiply the original complex kernel by a real number in [0,1]. -/
lemma integrand_factor (k : ℕ) (φ ψ : ℝ→ℂ) (X y v : ℝ) :
    CommonSeedUniversalKernel.integrand (PositiveSeedApproximation.approximation k φ)
      (PositiveSeedApproximation.approximation k ψ) X y v =
      ((PositiveHeightCutoff.cutoff k y * PositiveHeightCutoff.cutoff k (X^2*y/(v^2+y^2)) : ℝ):ℂ) *
        CommonSeedUniversalKernel.integrand φ ψ X y v := by
  simp only [CommonSeedUniversalKernel.integrand,PositiveSeedApproximation.eq_mul,
    map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
  ring

lemma factor_mem (k : ℕ) (y z : ℝ) :
    0≤PositiveHeightCutoff.cutoff k y*PositiveHeightCutoff.cutoff k z ∧
      PositiveHeightCutoff.cutoff k y*PositiveHeightCutoff.cutoff k z≤1 := by
  constructor
  · exact mul_nonneg (PositiveHeightCutoff.cutoff_nonneg _ _) (PositiveHeightCutoff.cutoff_nonneg _ _)
  · exact (mul_le_of_le_one_left (PositiveHeightCutoff.cutoff_nonneg k z)
      (PositiveHeightCutoff.cutoff_le_one k y)).trans (PositiveHeightCutoff.cutoff_le_one k z)

lemma norm_le (k : ℕ) (φ ψ : ℝ→ℂ) (X y v : ℝ) :
    ‖CommonSeedUniversalKernel.integrand (PositiveSeedApproximation.approximation k φ)
      (PositiveSeedApproximation.approximation k ψ) X y v‖≤
      ‖CommonSeedUniversalKernel.integrand φ ψ X y v‖ := by
  rw [integrand_factor,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (factor_mem k y (X^2*y/(v^2+y^2))).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (factor_mem k y _).2

lemma norm_sub_le (k : ℕ) (φ ψ : ℝ→ℂ) (X y v : ℝ) :
    ‖CommonSeedUniversalKernel.integrand (PositiveSeedApproximation.approximation k φ)
      (PositiveSeedApproximation.approximation k ψ) X y v -
        CommonSeedUniversalKernel.integrand φ ψ X y v‖≤
      ‖CommonSeedUniversalKernel.integrand φ ψ X y v‖ := by
  rw [integrand_factor,←sub_one_mul,norm_mul,←Complex.ofReal_one,←Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (factor_mem k y _).2)]
  apply mul_le_of_le_one_left (norm_nonneg _)
  linarith [(factor_mem k y (X^2*y/(v^2+y^2))).1]

lemma eventually_eq (φ ψ : ℝ→ℂ) {X y : ℝ} (hX : 0<X) (hy : 0<y) (v : ℝ) :
    ∀ᶠ k : ℕ in atTop, CommonSeedUniversalKernel.integrand
      (PositiveSeedApproximation.approximation k φ) (PositiveSeedApproximation.approximation k ψ) X y v =
      CommonSeedUniversalKernel.integrand φ ψ X y v := by
  have hz : 0<X^2*y/(v^2+y^2) := div_pos (mul_pos (sq_pos_of_pos hX) hy)
    (add_pos_of_nonneg_of_pos (sq_nonneg v) (sq_pos_of_pos hy))
  filter_upwards [PositiveSeedApproximation.eventually_eq φ hy,
    PositiveSeedApproximation.eventually_eq ψ hz] with k hk hk'
  simp only [CommonSeedUniversalKernel.integrand,hk,hk']

lemma ae_positive : ∀ᵐ p : ℝ×ℝ ∂((volume.restrict (Ioi (0:ℝ))).prod volume), 0<p.1 :=
  Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)

/-- Every actual cutoff kernel is absolutely integrable. -/
theorem integrable_approximation {φ ψ : ℝ→ℂ} (hφ : Measurable φ) (hψ : Measurable ψ) (X : ℝ)
    (hi : Integrable (Function.uncurry (CommonSeedUniversalKernel.integrand φ ψ X))
      ((volume.restrict (Ioi (0:ℝ))).prod volume)) (k : ℕ) :
    Integrable (Function.uncurry (CommonSeedUniversalKernel.integrand
      (PositiveSeedApproximation.approximation k φ) (PositiveSeedApproximation.approximation k ψ) X))
      ((volume.restrict (Ioi (0:ℝ))).prod volume) := by
  exact hi.norm.mono' (UniversalLogKernelCoordinates.measurable_integrand
    (measurable_approximation hφ k) (measurable_approximation hψ k) X).aestronglyMeasurable
    (Eventually.of_forall fun p => norm_le k φ ψ X p.1 p.2)

/-- L1 convergence for the exact complex kernel, using its own absolute norm as majorant. -/
theorem tendsto_L1 {φ ψ : ℝ→ℂ} (hφ : Measurable φ) (hψ : Measurable ψ) {X : ℝ} (hX : 0<X)
    (hi : Integrable (Function.uncurry (CommonSeedUniversalKernel.integrand φ ψ X))
      ((volume.restrict (Ioi (0:ℝ))).prod volume)) :
    Tendsto (fun k : ℕ => ∫p : ℝ×ℝ,
      ‖CommonSeedUniversalKernel.integrand (PositiveSeedApproximation.approximation k φ)
        (PositiveSeedApproximation.approximation k ψ) X p.1 p.2 -
        CommonSeedUniversalKernel.integrand φ ψ X p.1 p.2‖
      ∂((volume.restrict (Ioi (0:ℝ))).prod volume)) atTop (𝓝 0) := by
  have hm (k : ℕ) := ((integrable_approximation hφ hψ X hi k).sub' hi).norm.aestronglyMeasurable
  have hb (k : ℕ) : ∀ᵐ p : ℝ×ℝ ∂((volume.restrict (Ioi (0:ℝ))).prod volume),
      ‖‖CommonSeedUniversalKernel.integrand (PositiveSeedApproximation.approximation k φ)
        (PositiveSeedApproximation.approximation k ψ) X p.1 p.2 -
        CommonSeedUniversalKernel.integrand φ ψ X p.1 p.2‖‖≤
        ‖CommonSeedUniversalKernel.integrand φ ψ X p.1 p.2‖ := by
    exact Eventually.of_forall fun p => by rw [norm_norm]; exact norm_sub_le k φ ψ X p.1 p.2
  have ht : ∀ᵐ p : ℝ×ℝ ∂((volume.restrict (Ioi (0:ℝ))).prod volume),
      Tendsto (fun k : ℕ => ‖CommonSeedUniversalKernel.integrand
        (PositiveSeedApproximation.approximation k φ) (PositiveSeedApproximation.approximation k ψ) X p.1 p.2 -
          CommonSeedUniversalKernel.integrand φ ψ X p.1 p.2‖) atTop (𝓝 (0:ℝ)) := by
    filter_upwards [ae_positive] with p hp
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_eq φ ψ hX hp p.2] with k hk
    simp [hk]
  simpa only [integral_zero,Function.uncurry] using tendsto_integral_of_dominated_convergence
    (fun p : ℝ×ℝ => ‖CommonSeedUniversalKernel.integrand φ ψ X p.1 p.2‖) hm hi.norm hb ht

/-- Convergence of the literal iterated universal values, retaining phases and conjugations. -/
theorem tendsto_value {φ ψ : ℝ→ℂ} (hφ : Measurable φ) (hψ : Measurable ψ) {X : ℝ} (hX : 0<X)
    (hi : Integrable (Function.uncurry (CommonSeedUniversalKernel.integrand φ ψ X))
      ((volume.restrict (Ioi (0:ℝ))).prod volume)) :
    Tendsto (fun k : ℕ => CommonSeedUniversalKernel.value
      (PositiveSeedApproximation.approximation k φ) (PositiveSeedApproximation.approximation k ψ) X)
      atTop (𝓝 (CommonSeedUniversalKernel.value φ ψ X)) := by
  have hm (k : ℕ) := (integrable_approximation hφ hψ X hi k).aestronglyMeasurable
  have hb (k : ℕ) : ∀ᵐ p : ℝ×ℝ ∂((volume.restrict (Ioi (0:ℝ))).prod volume),
      ‖CommonSeedUniversalKernel.integrand (PositiveSeedApproximation.approximation k φ)
        (PositiveSeedApproximation.approximation k ψ) X p.1 p.2‖≤
        ‖CommonSeedUniversalKernel.integrand φ ψ X p.1 p.2‖ := Eventually.of_forall fun p : ℝ×ℝ => norm_le k φ ψ X p.1 p.2
  have ht : ∀ᵐ p : ℝ×ℝ ∂((volume.restrict (Ioi (0:ℝ))).prod volume),
      Tendsto (fun k : ℕ => CommonSeedUniversalKernel.integrand
        (PositiveSeedApproximation.approximation k φ) (PositiveSeedApproximation.approximation k ψ) X p.1 p.2)
        atTop (𝓝 (CommonSeedUniversalKernel.integrand φ ψ X p.1 p.2)) := by
    filter_upwards [ae_positive] with p hp
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_eq φ ψ hX hp p.2] with k hk
    exact hk.symm
  have h := tendsto_integral_of_dominated_convergence
    (fun p : ℝ×ℝ => ‖CommonSeedUniversalKernel.integrand φ ψ X p.1 p.2‖) hm hi.norm hb ht
  have he (k : ℕ) : (∫p : ℝ×ℝ, Function.uncurry (CommonSeedUniversalKernel.integrand
      (PositiveSeedApproximation.approximation k φ) (PositiveSeedApproximation.approximation k ψ) X) p
      ∂((volume.restrict (Ioi (0:ℝ))).prod volume)) =
      CommonSeedUniversalKernel.value (PositiveSeedApproximation.approximation k φ)
        (PositiveSeedApproximation.approximation k ψ) X :=
    integral_prod _ (integrable_approximation hφ hψ X hi k)
  have he0 : (∫p : ℝ×ℝ, CommonSeedUniversalKernel.integrand φ ψ X p.1 p.2
      ∂((volume.restrict (Ioi (0:ℝ))).prod volume))=CommonSeedUniversalKernel.value φ ψ X :=
    integral_prod _ hi
  simpa only [he,he0] using h

end DirichletWeylBound.UniversalKernelCutoffLimit
