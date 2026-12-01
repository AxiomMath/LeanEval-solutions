module

public import LeanEval.DirichletWeyl.WeylBoundDraft.KLCompactLinear

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.KLCompactForward
open Complex Set MeasureTheory PositiveWeightedL2Core KLHilbertMeasures

/-- The actual forward KL integral against `dx/x`, with no spectral normalization factor. -/
def raw (f : core) (t : Positive) : ℂ :=
  ∫ x : Positive, f.val x * BesselK.K (I * (t : ℝ)) x ∂spatial

lemma continuous_K_zero : Continuous (fun x : Positive => BesselK.K 0 x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (BesselK.hasDerivAt_K_x 0 x.property).continuousAt.comp continuous_subtype_val.continuousAt

lemma integrable_majorant (f : core) :
    Integrable (fun x : Positive => ‖f.val x‖ * ‖BesselK.K 0 x‖) spatial :=
  ((continuous f).norm.mul continuous_K_zero.norm).integrable_of_hasCompactSupport (compact f).norm.mul_right

lemma measurable_kernel (f : core) :
    Measurable (fun p : Positive × Positive => f.val p.2 * BesselK.K (I * (p.1 : ℝ)) p.2) := by
  have hK : Measurable (fun p : Positive × Positive => BesselK.K (I * (p.1 : ℝ)) p.2) :=
    KLSpatialKernel.measurable_K.comp (f := fun p : Positive × Positive => ((p.1 : ℝ), (p.2 : ℝ)))
      (by fun_prop)
  exact ((continuous f).measurable.comp measurable_snd).mul hK

lemma integrable_kernel (f : core) (t : Positive) :
    Integrable (fun x : Positive => f.val x * BesselK.K (I * (t : ℝ)) x) spatial := by
  apply (integrable_majorant f).mono'
    ((measurable_kernel f).comp (f := fun x : Positive => (t, x)) (by fun_prop)).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  change ‖f.val x * BesselK.K (I * (t : ℝ)) x‖ ≤ ‖f.val x‖ * ‖BesselK.K 0 x‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (KLSpatialKernel.norm_K_le_zero t x.property) (norm_nonneg _)

lemma measurable_raw (f : core) : Measurable (raw f) :=
  (measurable_kernel f).stronglyMeasurable.integral_prod_right'.measurable

lemma norm_raw_le (f : core) (t : Positive) :
    ‖raw f t‖ ≤ ∫ x : Positive, ‖f.val x‖ * ‖BesselK.K 0 x‖ ∂spatial := by
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_ae (integrable_kernel f t).norm (integrable_majorant f)
  apply Filter.Eventually.of_forall
  intro x
  change ‖f.val x * BesselK.K (I * (t : ℝ)) x‖ ≤ ‖f.val x‖ * ‖BesselK.K 0 x‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (KLSpatialKernel.norm_K_le_zero t x.property) (norm_nonneg _)

/-- Compact spatial seeds give locally integrable spectral transforms even before the L² bound. -/
lemma locallyIntegrable_raw (f : core) : LocallyIntegrable (raw f) spectral := by
  apply (locallyIntegrable_const (∫ x : Positive, ‖f.val x‖ * ‖BesselK.K 0 x‖ ∂spatial)).mono
    (measurable_raw f).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro t
  exact (norm_raw_le f t).trans (le_abs_self _)

/-- Exact identification of the forward formula with the ordinary positive-axis integral. -/
theorem raw_eq_integral (f : core) (t : Positive) :
    raw f t = ∫ x : ℝ in Ioi 0, extend f x * BesselK.K (I * (t : ℝ)) x / (x : ℂ) := by
  unfold raw
  have he : (fun x : Positive => f.val x * BesselK.K (I * (t : ℝ)) x) =
      fun x : Positive => extend f x * BesselK.K (I * (t : ℝ)) x := by
    funext x
    rw [extend_apply]
  rw [he, integral_spatial (fun x : ℝ => extend f x * BesselK.K (I * (t : ℝ)) x)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  simp only [spatialWeight, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one]
  ring

/-- Absolute integrability of the actual mixed compact spectral/spatial pairing. -/
lemma integrable_pair (g f : core) :
    Integrable (fun p : Positive × Positive =>
      starRingEnd ℂ (g.val p.1) * (f.val p.2 * BesselK.K (I * (p.1 : ℝ)) p.2))
      (spectral.prod spatial) := by
  have hg : Integrable g.val spectral := (continuous g).integrable_of_hasCompactSupport (compact g)
  apply (hg.norm.mul_prod (integrable_majorant f)).mono'
    (((continuous_conj.measurable.comp ((continuous g).measurable.comp measurable_fst)).mul
      (measurable_kernel f)).aestronglyMeasurable)
  apply Filter.Eventually.of_forall
  intro p
  change ‖starRingEnd ℂ (g.val p.1) * (f.val p.2 * BesselK.K (I * (p.1 : ℝ)) p.2)‖ ≤
    ‖g.val p.1‖ * (‖f.val p.2‖ * ‖BesselK.K 0 p.2‖)
  simp only [norm_mul, RCLike.norm_conj]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (KLSpatialKernel.norm_K_le_zero p.1 p.2.property) (norm_nonneg _))
    (norm_nonneg _)

/-- Genuine compact Fubini: spatial pairing with synthesis equals spectral pairing with forward. -/
theorem pairing (g f : core) :
    inner ℂ (KLCompactLinear.synthesis g) (toLp spatial f) =
      ∫ t : Positive, starRingEnd ℂ (g.val t) * raw f t ∂spectral := by
  rw [L2.inner_def]
  calc
    (∫ x : Positive, inner ℂ (KLCompactLinear.synthesis g x) (toLp spatial f x) ∂spatial) =
        ∫ x : Positive, ∫ t : Positive,
          starRingEnd ℂ (g.val t) * (f.val x * BesselK.K (I * (t : ℝ)) x) ∂spectral ∂spatial := by
      apply integral_congr_ae
      filter_upwards [KLCompactLinear.synthesis_ae g, toLp_ae spatial f] with x hg hf
      rw [hg, hf, RCLike.inner_apply, KLCompactLinear.raw, ← integral_conj, ← integral_const_mul]
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro t
      dsimp only
      rw [map_mul, KLSpatialKernel.real_K]
      ring
    _ = ∫ t : Positive, ∫ x : Positive,
          starRingEnd ℂ (g.val t) * (f.val x * BesselK.K (I * (t : ℝ)) x) ∂spatial ∂spectral :=
      (integral_integral_swap (integrable_pair g f)).symm
    _ = _ := by simp only [integral_const_mul, raw]

end DirichletWeylBound.KLCompactForward
