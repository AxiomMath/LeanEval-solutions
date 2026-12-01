module

public import LeanEval.DirichletWeyl.WeylBoundDraft.KLHilbertAdjoint

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.KLIntegrableForward
open Complex Set MeasureTheory PositiveWeightedL2Core KLHilbertMeasures KLHilbertIsometry
open scoped Manifold ContDiff Topology

/-- Actual forward integral for spatial functions with an integrable K-zero majorant. -/
def raw (f : Positive → ℂ) (t : ℝ) : ℂ :=
  ∫ x : Positive, f x * BesselK.K (I*t) x ∂spatial

lemma raw_eq_integral (f : ℝ → ℂ) (t : ℝ) :
    raw (fun x : Positive => f x) t =
      ∫ x : ℝ in Ioi 0, f x * BesselK.K (I*t) x / (x:ℂ) := by
  unfold raw
  rw [integral_spatial (fun x : ℝ => f x * BesselK.K (I*t) x)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  simp only [spatialWeight, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one]
  ring

lemma measurable_kernel {f : Positive → ℂ} (hf : Continuous f) :
    Measurable (fun p : ℝ × Positive => f p.2 * BesselK.K (I*p.1) p.2) := by
  exact (hf.measurable.comp measurable_snd).mul
    (KLSpatialKernel.measurable_K.comp (f := fun p : ℝ × Positive => (p.1,(p.2:ℝ))) (by fun_prop))

lemma integrable_kernel {f : Positive → ℂ} (hf : Continuous f)
    (hi : Integrable (fun x => ‖f x‖*‖BesselK.K 0 x‖) spatial) (t : ℝ) :
    Integrable (fun x : Positive => f x * BesselK.K (I*t) x) spatial := by
  apply hi.mono' ((measurable_kernel hf).comp (f := fun x : Positive => (t,x))
    (by fun_prop)).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  dsimp only [Function.comp_apply]
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (KLSpatialKernel.norm_K_le_zero t x.property) (norm_nonneg _)

lemma norm_raw_le {f : Positive → ℂ} (hf : Continuous f)
    (hi : Integrable (fun x => ‖f x‖*‖BesselK.K 0 x‖) spatial) (t : ℝ) :
    ‖raw f t‖ ≤ ∫ x : Positive, ‖f x‖*‖BesselK.K 0 x‖ ∂spatial := by
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_ae (integrable_kernel hf hi t).norm hi
  apply Filter.Eventually.of_forall
  intro x
  dsimp only [Function.comp_apply]
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (KLSpatialKernel.norm_K_le_zero t x.property) (norm_nonneg _)

/-- The absolute majorant is uniform over all real orders, so the true integral is continuous. -/
theorem continuous_raw {f : Positive → ℂ} (hf : Continuous f)
    (hi : Integrable (fun x => ‖f x‖*‖BesselK.K 0 x‖) spatial) : Continuous (raw f) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply continuousAt_of_dominated (bound := fun x => ‖f x‖*‖BesselK.K 0 x‖)
  · exact Filter.Eventually.of_forall (fun t => (integrable_kernel hf hi t).aestronglyMeasurable)
  · apply Filter.Eventually.of_forall
    intro s
    apply Filter.Eventually.of_forall
    intro x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (KLSpatialKernel.norm_K_le_zero s x.property) (norm_nonneg _)
  · exact hi
  · apply Filter.Eventually.of_forall
    intro x
    exact continuousAt_const.mul
      ((BesselK.differentiable_K_order x.property).continuous.continuousAt.comp
        (continuous_const.mul Complex.continuous_ofReal).continuousAt)

lemma integrable_pair (g : core) {f : Positive → ℂ} (hf : Continuous f)
    (hi : Integrable (fun x => ‖f x‖*‖BesselK.K 0 x‖) spatial) :
    Integrable (fun p : Positive × Positive =>
      starRingEnd ℂ (g.val p.1) * (f p.2 * BesselK.K (I*(p.1:ℝ)) p.2))
      (spectral.prod spatial) := by
  have hg : Integrable g.val spectral := (continuous g).integrable_of_hasCompactSupport (compact g)
  apply (hg.norm.mul_prod hi).mono'
    (((continuous_conj.measurable.comp ((continuous g).measurable.comp measurable_fst)).mul
      ((measurable_kernel hf).comp (f := fun p : Positive × Positive => ((p.1:ℝ),p.2))
        (by fun_prop))).aestronglyMeasurable)
  apply Filter.Eventually.of_forall
  intro p
  change ‖starRingEnd ℂ (g.val p.1) * (f p.2 * BesselK.K (I*(p.1:ℝ)) p.2)‖ ≤
    ‖g.val p.1‖ * (‖f p.2‖ * ‖BesselK.K 0 p.2‖)
  simp only [norm_mul, RCLike.norm_conj]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (KLSpatialKernel.norm_K_le_zero p.1 p.2.property) (norm_nonneg _))
    (norm_nonneg _)

/-- Absolute mixed Fubini identifies the Hilbert pairing for a noncompact spatial representative. -/
theorem pairing (g : core) {f : Positive → ℂ} (hf : Continuous f)
    (hi : Integrable (fun x => ‖f x‖*‖BesselK.K 0 x‖) spatial)
    (F : Hspace) (hF : (F : Positive → ℂ) =ᵐ[spatial] f) :
    inner ℂ (KLCompactLinear.synthesis g) F =
      ∫ t : Positive, starRingEnd ℂ (g.val t) * raw f t ∂spectral := by
  rw [L2.inner_def]
  calc
    (∫ x : Positive, inner ℂ (KLCompactLinear.synthesis g x) (F x) ∂spatial) =
        ∫ x : Positive, ∫ t : Positive,
          starRingEnd ℂ (g.val t) * (f x * BesselK.K (I*(t:ℝ)) x) ∂spectral ∂spatial := by
      apply integral_congr_ae
      filter_upwards [KLCompactLinear.synthesis_ae g, hF] with x hg hfx
      rw [hg, hfx, RCLike.inner_apply, KLCompactLinear.raw, ← integral_conj, ← integral_const_mul]
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro t
      dsimp only
      rw [map_mul, KLSpatialKernel.real_K]
      ring
    _ = ∫ t : Positive, ∫ x : Positive,
          starRingEnd ℂ (g.val t) * (f x * BesselK.K (I*(t:ℝ)) x) ∂spatial ∂spectral :=
      (integral_integral_swap (integrable_pair g hf hi)).symm
    _ = _ := by simp only [integral_const_mul, raw]

/-- The actual noncompact forward integral agrees with the true Hilbert adjoint. -/
theorem forward_ae {f : Positive → ℂ} (hf : Continuous f)
    (hi : Integrable (fun x => ‖f x‖*‖BesselK.K 0 x‖) spatial)
    (F : Hspace) (hF : (F : Positive → ℂ) =ᵐ[spatial] f) :
    (forward F : Positive → ℂ) =ᵐ[spectral] (fun t => raw f t) := by
  have he : Topology.IsOpenEmbedding (Subtype.val : Positive → ℝ) :=
    isOpen_Ioi.isOpenEmbedding_subtypeVal
  let : ChartedSpace ℝ Positive := he.singletonChartedSpace
  let : IsManifold 𝓘(ℝ, ℝ) ∞ Positive := he.isManifold_singleton
  apply ae_eq_of_integral_contMDiff_smul_eq 𝓘(ℝ, ℝ)
    ((Lp.memLp (forward F)).locallyIntegrable (by norm_num))
    ((continuous_raw hf hi).comp continuous_subtype_val).locallyIntegrable
  intro g hg hc
  let G : core := ⟨fun t => (g t : ℂ), continuous_ofReal.comp hg.continuous,
    hc.comp_left (g := Complex.ofReal) rfl⟩
  have h := embedding.toContinuousLinearMap.adjoint_inner_right (toLp spectral G) F
  change inner ℂ (toLp spectral G) (forward F) = inner ℂ (embedding (toLp spectral G)) F at h
  rw [embedding_toLp, pairing G hf hi F hF, L2.inner_def] at h
  calc
    (∫ t : Positive, g t • forward F t ∂spectral) =
        ∫ t : Positive, inner ℂ (toLp spectral G t) (forward F t) ∂spectral := by
      apply integral_congr_ae
      filter_upwards [toLp_ae spectral G] with t ht
      rw [ht, RCLike.inner_apply]
      simp only [G, conj_ofReal, Complex.real_smul]
      ring
    _ = ∫ t : Positive, starRingEnd ℂ (G.val t) * raw f t ∂spectral := h
    _ = _ := by simp only [G, conj_ofReal, Complex.real_smul, Function.comp_apply]

end DirichletWeylBound.KLIntegrableForward
