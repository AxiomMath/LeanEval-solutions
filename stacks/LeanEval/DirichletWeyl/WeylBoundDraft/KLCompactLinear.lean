module

public import LeanEval.DirichletWeyl.WeylBoundDraft.KLHilbertMeasures
public import LeanEval.DirichletWeyl.WeylBoundDraft.KLCompactIsometry

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.KLCompactLinear
open Complex Set MeasureTheory PositiveWeightedL2Core KLHilbertMeasures

/-- Literal KL synthesis, written as integration against the exact spectral measure. -/
def raw (f : core) (x : Positive) : ℂ :=
  ∫ t : Positive, f.val t * BesselK.K (I * (t : ℝ)) x ∂spectral

lemma integrable_kernel (f : core) (x : Positive) :
    Integrable (fun t : Positive => f.val t * BesselK.K (I * (t : ℝ)) x) spectral := by
  have hK : Continuous (fun t : Positive => BesselK.K (I * (t : ℝ)) x) :=
    (BesselK.differentiable_K_order x.property).continuous.comp (by fun_prop)
  exact ((continuous f).mul hK).integrable_of_hasCompactSupport (compact f).mul_right

lemma raw_add (f g : core) (x : Positive) : raw (f + g) x = raw f x + raw g x := by
  simp only [raw, Submodule.coe_add, Pi.add_apply, add_mul]
  exact integral_add (integrable_kernel f x) (integrable_kernel g x)

lemma raw_smul (c : ℂ) (f : core) (x : Positive) : raw (c • f) x = c • raw f x := by
  simp only [raw, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul c _

lemma measurable_raw (f : core) : Measurable (raw f) := by
  have hK : Measurable (fun p : Positive × Positive => BesselK.K (I * (p.2 : ℝ)) p.1) :=
    KLSpatialKernel.measurable_K.comp (f := fun p : Positive × Positive => ((p.2 : ℝ), (p.1 : ℝ)))
      (by fun_prop)
  exact (((continuous f).measurable.comp measurable_snd).mul hK).stronglyMeasurable.integral_prod_right'.measurable

/-- Exact identification with the previously proved `2/pi²` synthesis, including its normalization. -/
theorem raw_eq_synthesis (f : core) (x : Positive) :
    raw f x = KLCompactIsometry.synthesis (extend f) x := by
  unfold raw
  have he : (fun t : Positive => f.val t * BesselK.K (I * (t : ℝ)) x) =
      fun t : Positive => extend f t * BesselK.K (I * (t : ℝ)) x := by
    funext t
    rw [extend_apply]
  rw [he, integral_spectral (fun t : ℝ => extend f t * BesselK.K (I * t) x)]
  unfold KLCompactIsometry.synthesis
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp only [spectralWeight, KLSpectralPacketLimit.weight, Complex.real_smul,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]
  ring

lemma memLp_raw (f : core) : MemLp (raw f) 2 spatial := by
  apply (memLp_two_iff_integrable_sq_norm (measurable_raw f).aestronglyMeasurable).mpr
  have hi := (KLCompactIsometry.isometry (PositiveComplexL2Tests.lower_pos (ambient f))
    (continuous_extend f) (compact_extend f) (PositiveComplexL2Tests.support_bounds (ambient f))).1
  have he : Integrable (fun x : Positive => ‖KLCompactIsometry.synthesis (extend f) x‖^2) spatial := by
    rw [integrable_spatial (fun x : ℝ => ‖KLCompactIsometry.synthesis (extend f) x‖ ^ 2)]
    simpa only [spatialWeight, smul_eq_mul, one_div, div_eq_mul_inv, mul_comm, mul_one, one_mul] using hi
  simpa only [raw_eq_synthesis] using he

/-- The actual compact synthesis as a complex-linear map into the exact spatial Hilbert space. -/
def synthesis : core →ₗ[ℂ] Hspace where
  toFun f := (memLp_raw f).toLp (raw f)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(memLp_raw (f + g)).coeFn_toLp,
      Lp.coeFn_add ((memLp_raw f).toLp (raw f)) ((memLp_raw g).toLp (raw g)),
      (memLp_raw f).coeFn_toLp, (memLp_raw g).coeFn_toLp] with x hfg hadd hf hg
    rw [hfg, hadd, Pi.add_apply, hf, hg, raw_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(memLp_raw (c • f)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_raw f).toLp (raw f)),
      (memLp_raw f).coeFn_toLp] with x hcf hsmul hf
    simp only [RingHom.id_apply]
    rw [hcf, hsmul, Pi.smul_apply, hf, raw_smul]

lemma synthesis_ae (f : core) : (synthesis f : Positive → ℂ) =ᵐ[spatial] raw f :=
  (memLp_raw f).coeFn_toLp

lemma norm_sq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : Lp ℂ 2 μ) :
    ‖f‖ ^ 2 = ∫ t, ‖f t‖ ^ 2 ∂μ := by
  have h := congrArg (RCLike.re : ℂ → ℝ) (@L2.inner_def α ℂ ℂ _ _ _ _ _ f f)
  rw [← integral_re] at h
  · simpa only [← norm_sq_eq_re_inner] using h
  · exact L2.integrable_inner f f

/-- The compact map preserves the exact weighted Hilbert norm, by the genuine KL integral theorem. -/
theorem norm_synthesis (f : core) : ‖synthesis f‖ = ‖toLp spectral f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_integral, norm_sq_integral]
  calc
    (∫ x : Positive, ‖synthesis f x‖ ^ 2 ∂spatial) =
        ∫ x : Positive, ‖KLCompactIsometry.synthesis (extend f) x‖ ^ 2 ∂spatial := by
      apply integral_congr_ae
      filter_upwards [synthesis_ae f] with x hx
      rw [hx, raw_eq_synthesis]
    _ = (2 / Real.pi ^ 2) * ∫ t : ℝ in Ioi 0,
        ‖extend f t‖ ^ 2 * t * Real.sinh (Real.pi * t) := by
      rw [integral_spatial (fun x : ℝ => ‖KLCompactIsometry.synthesis (extend f) x‖ ^ 2)]
      simpa only [spatialWeight, smul_eq_mul, one_div, div_eq_mul_inv, mul_comm, mul_one, one_mul] using
        (KLCompactIsometry.isometry (PositiveComplexL2Tests.lower_pos (ambient f))
          (continuous_extend f) (compact_extend f)
          (PositiveComplexL2Tests.support_bounds (ambient f))).2
    _ = ∫ t : Positive, ‖extend f t‖ ^ 2 ∂spectral := by
      rw [integral_spectral (fun t : ℝ => ‖extend f t‖ ^ 2), ← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      simp only [spectralWeight, smul_eq_mul]
      ring
    _ = ∫ t : Positive, ‖toLp spectral f t‖ ^ 2 ∂spectral := by
      apply integral_congr_ae
      filter_upwards [toLp_ae spectral f] with t ht
      rw [ht, extend_apply]

end DirichletWeylBound.KLCompactLinear
