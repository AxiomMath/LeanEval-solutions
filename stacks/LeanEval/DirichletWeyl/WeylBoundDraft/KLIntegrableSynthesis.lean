module

public import LeanEval.DirichletWeyl.WeylBoundDraft.KLHilbertAdjoint

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.KLIntegrableSynthesis
open Complex Set MeasureTheory PositiveWeightedL2Core KLHilbertMeasures KLHilbertIsometry
open scoped Manifold ContDiff Topology

/-- Actual synthesis for any integrable positive spectral function, in the exact weighted measure. -/
def raw (h : Positive → ℂ) (x : Positive) : ℂ :=
  ∫t:Positive,h t*BesselK.K (I*(t:ℝ)) x ∂spectral

lemma integrable_kernel {h : Positive → ℂ} (hh : Continuous h) (hi : Integrable h spectral)
    (x : Positive) : Integrable (fun t : Positive => h t*BesselK.K (I*(t:ℝ)) x) spectral := by
  have hK : Continuous (fun t : Positive => BesselK.K (I*(t:ℝ)) x) :=
    (BesselK.differentiable_K_order x.property).continuous.comp (by fun_prop)
  apply (hi.norm.mul_const ‖BesselK.K 0 x‖).mono' (hh.mul hK).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro t
  change ‖h t*BesselK.K (I*(t:ℝ)) x‖ ≤ ‖h t‖*‖BesselK.K 0 x‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (KLSpatialKernel.norm_K_le_zero t x.property) (norm_nonneg _)

lemma continuous_raw {h : Positive → ℂ} (hh : Continuous h) (hi : Integrable h spectral) :
    Continuous (raw h) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hK := (KLCompactForward.continuous_K_zero.continuousAt (x := x)).norm
  have hb : ∀ᶠ (y : Positive) in nhds x, ‖BesselK.K 0 y‖≤‖BesselK.K 0 x‖+1 :=
    (hK.tendsto.eventually (gt_mem_nhds (lt_add_one _))).mono (fun _ h => h.le)
  apply continuousAt_of_dominated (bound := fun t => ‖h t‖*(‖BesselK.K 0 x‖+1))
  · exact Filter.Eventually.of_forall (fun y => (integrable_kernel hh hi y).aestronglyMeasurable)
  · filter_upwards [hb] with y hy
    apply Filter.Eventually.of_forall
    intro t
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((KLSpatialKernel.norm_K_le_zero t y.property).trans hy) (norm_nonneg _)
  · exact hi.norm.mul_const _
  · apply Filter.Eventually.of_forall
    intro t
    exact continuousAt_const.mul ((BesselK.hasDerivAt_K_x (I*(t:ℝ)) x.property).continuousAt.comp
      continuous_subtype_val.continuousAt)

lemma raw_eq_synthesis (h : ℝ → ℂ) (x : Positive) :
    raw (fun t : Positive => h t) x = KLCompactIsometry.synthesis h x := by
  unfold raw
  rw [integral_spectral (fun t : ℝ => h t*BesselK.K (I*t) x)]
  unfold KLCompactIsometry.synthesis
  rw [←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp only [spectralWeight, KLSpectralPacketLimit.weight, Complex.real_smul,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]
  ring

lemma integrable_pair (g : core) {h : Positive → ℂ} (hh : Continuous h) (hi : Integrable h spectral) :
    Integrable (fun p : Positive×Positive =>
      starRingEnd ℂ (g.val p.2)*(h p.1*BesselK.K (I*(p.1:ℝ)) p.2)) (spectral.prod spatial) := by
  have hk : Measurable (fun p : Positive×Positive => BesselK.K (I*(p.1:ℝ)) p.2) :=
    KLSpatialKernel.measurable_K.comp (f := fun p : Positive×Positive => ((p.1:ℝ),(p.2:ℝ))) (by fun_prop)
  apply (hi.norm.mul_prod (KLCompactForward.integrable_majorant g)).mono'
    (((continuous_conj.measurable.comp ((continuous g).measurable.comp measurable_snd)).mul
      ((hh.measurable.comp measurable_fst).mul hk)).aestronglyMeasurable)
  apply Filter.Eventually.of_forall
  intro p
  change ‖starRingEnd ℂ (g.val p.2)*(h p.1*BesselK.K (I*(p.1:ℝ)) p.2)‖ ≤
    ‖h p.1‖*(‖g.val p.2‖*‖BesselK.K 0 p.2‖)
  simp only [norm_mul, RCLike.norm_conj]
  nlinarith [mul_le_mul_of_nonneg_left (KLSpatialKernel.norm_K_le_zero p.1 p.2.property)
    (mul_nonneg (norm_nonneg (g.val p.2)) (norm_nonneg (h p.1)))]

/-- Absolute mixed Fubini against genuine compact spatial tests identifies synthesis weakly. -/
theorem pairing (g : core) {h : Positive → ℂ} (hh : Continuous h) (hi : Integrable h spectral)
    (H : Hspec) (hH : (H : Positive → ℂ) =ᵐ[spectral] h) :
    inner ℂ (toLp spatial g) (embedding H) =
      ∫x:Positive,starRingEnd ℂ (g.val x)*raw h x ∂spatial := by
  have hadj := embedding.toContinuousLinearMap.adjoint_inner_left H (toLp spatial g)
  change inner ℂ (forward (toLp spatial g)) H = inner ℂ (toLp spatial g) (embedding H) at hadj
  rw [←hadj, L2.inner_def]
  calc
    (∫t:Positive,inner ℂ (forward (toLp spatial g) t) (H t) ∂spectral) =
        ∫t:Positive,∫x:Positive,starRingEnd ℂ (g.val x)*(h t*BesselK.K (I*(t:ℝ)) x) ∂spatial ∂spectral := by
      apply integral_congr_ae
      filter_upwards [KLHilbertAdjoint.forward_ae g,hH] with t ht hh'
      rw [ht, hh', RCLike.inner_apply, KLCompactForward.raw, ←integral_conj, ←integral_const_mul]
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro x
      dsimp only
      rw [map_mul, KLSpatialKernel.real_K]
      ring
    _ = ∫x:Positive,∫t:Positive,starRingEnd ℂ (g.val x)*(h t*BesselK.K (I*(t:ℝ)) x) ∂spectral ∂spatial :=
      integral_integral_swap (integrable_pair g hh hi)
    _ = _ := by simp only [integral_const_mul,raw]

/-- The actual continuous synthesis represents the Hilbert isometry; no spatial range assertion. -/
theorem embedding_ae {h : Positive → ℂ} (hh : Continuous h) (hi : Integrable h spectral)
    (H : Hspec) (hH : (H : Positive → ℂ) =ᵐ[spectral] h) :
    (embedding H : Positive → ℂ) =ᵐ[spatial] raw h := by
  have he : Topology.IsOpenEmbedding (Subtype.val : Positive → ℝ) :=
    isOpen_Ioi.isOpenEmbedding_subtypeVal
  let : ChartedSpace ℝ Positive := he.singletonChartedSpace
  let : IsManifold 𝓘(ℝ,ℝ) ∞ Positive := he.isManifold_singleton
  apply ae_eq_of_integral_contMDiff_smul_eq 𝓘(ℝ,ℝ)
    ((Lp.memLp (embedding H)).locallyIntegrable (by norm_num)) (continuous_raw hh hi).locallyIntegrable
  intro g hg hc
  let G : core := ⟨fun x => (g x:ℂ),continuous_ofReal.comp hg.continuous,
    hc.comp_left (g := Complex.ofReal) rfl⟩
  have hp := pairing G hh hi H hH
  rw [L2.inner_def] at hp
  calc
    (∫x:Positive,g x • embedding H x ∂spatial) =
        ∫x:Positive,inner ℂ (toLp spatial G x) (embedding H x) ∂spatial := by
      apply integral_congr_ae
      filter_upwards [toLp_ae spatial G] with x hx
      rw [hx,RCLike.inner_apply]
      simp only [G,conj_ofReal,Complex.real_smul]
      ring
    _ = ∫x:Positive,starRingEnd ℂ (G.val x)*raw h x ∂spatial := hp
    _ = _ := by simp only [G,conj_ofReal,Complex.real_smul]

end DirichletWeylBound.KLIntegrableSynthesis
