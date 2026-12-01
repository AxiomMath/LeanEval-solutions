module

public import LeanEval.DirichletWeyl.WeylBoundDraft.KLRangeSynthesis
public import LeanEval.DirichletWeyl.WeylBoundDraft.KLSpectralEnvelope

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.KLDecaySynthesis
open Complex Set MeasureTheory PositiveWeightedL2Core KLHilbertMeasures KLHilbertIsometry
open KLSpectralEnvelope KLIntegrableSynthesis
open scoped Manifold ContDiff Topology

/-- Absolute inverse KL integration only needs the actual order-decay envelope. -/
lemma integrable_kernel {h : Positive→ℂ} (hh : Continuous h)
    (hi : Integrable (fun t : Positive => ‖h t‖*envelope t) spectral) (x : Positive) :
    Integrable (fun t : Positive => h t*BesselK.K (I*(t:ℝ)) x) spectral := by
  have hK : Continuous (fun t : Positive => BesselK.K (I*(t:ℝ)) x) :=
    (BesselK.differentiable_K_order x.property).continuous.comp (by fun_prop)
  apply (hi.mul_const (spatialFactor x)).mono' (hh.mul hK).aestronglyMeasurable
  filter_upwards [] with t
  change ‖h t*BesselK.K (I*(t:ℝ)) x‖≤_
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left (kernel_bound t x) (norm_nonneg _)).trans_eq (by ring)

lemma continuous_raw {h : Positive→ℂ} (hh : Continuous h)
    (hi : Integrable (fun t : Positive => ‖h t‖*envelope t) spectral) : Continuous (raw h) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hb : ∀ᶠy : Positive in nhds x,spatialFactor y≤spatialFactor x+1 :=
    (continuous_spatialFactor.continuousAt.tendsto.eventually (gt_mem_nhds (lt_add_one _))).mono (fun _ h => h.le)
  apply continuousAt_of_dominated (bound:=fun t : Positive => (‖h t‖*envelope t)*(spatialFactor x+1))
  · exact Filter.Eventually.of_forall (fun y => (integrable_kernel hh hi y).aestronglyMeasurable)
  · filter_upwards [hb] with y hy
    filter_upwards [] with t
    rw [norm_mul]
    calc
      _ ≤ ‖h t‖*(envelope t*spatialFactor y) := mul_le_mul_of_nonneg_left (kernel_bound t y) (norm_nonneg _)
      _ ≤ ‖h t‖*(envelope t*(spatialFactor x+1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy (envelope_nonneg _)) (norm_nonneg _)
      _ = _ := by ring
  · exact hi.mul_const _
  · filter_upwards [] with t
    exact continuousAt_const.mul ((BesselK.hasDerivAt_K_x (I*(t:ℝ)) x.property).continuousAt.comp
      continuous_subtype_val.continuousAt)

lemma integrable_pair (g : core) {h : Positive→ℂ} (hh : Continuous h)
    (hi : Integrable (fun t : Positive => ‖h t‖*envelope t) spectral) :
    Integrable (fun p : Positive×Positive => starRingEnd ℂ (g.val p.2)*
      (h p.1*BesselK.K (I*(p.1:ℝ)) p.2)) (spectral.prod spatial) := by
  have hs : Integrable (fun x : Positive => ‖g.val x‖*spatialFactor x) spatial :=
    ((continuous g).norm.mul continuous_spatialFactor).integrable_of_hasCompactSupport (compact g).norm.mul_right
  have hk : Measurable (fun p : Positive×Positive => BesselK.K (I*(p.1:ℝ)) p.2) :=
    KLSpatialKernel.measurable_K.comp (f:=fun p : Positive×Positive => ((p.1:ℝ),(p.2:ℝ))) (by fun_prop)
  apply (hi.mul_prod hs).mono'
    (((continuous_conj.measurable.comp ((continuous g).measurable.comp measurable_snd)).mul
      ((hh.measurable.comp measurable_fst).mul hk)).aestronglyMeasurable)
  filter_upwards [] with p
  change ‖starRingEnd ℂ (g.val p.2)*(h p.1*BesselK.K (I*(p.1:ℝ)) p.2)‖≤_
  rw [norm_mul,RCLike.norm_conj,norm_mul]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (kernel_bound p.1 p.2) (norm_nonneg _))
    (norm_nonneg _)).trans_eq (by ring)

/-- The true continuous inverse integral represents the Hilbert isometry, without spectral L1. -/
lemma embedding_ae {h : Positive→ℂ} (hh : Continuous h)
    (hi : Integrable (fun t : Positive => ‖h t‖*envelope t) spectral)
    (H : Hspec) (hH : (H : Positive→ℂ)=ᵐ[spectral] h) :
    (embedding H : Positive→ℂ)=ᵐ[spatial] raw h := by
  have he : Topology.IsOpenEmbedding (Subtype.val : Positive→ℝ) := isOpen_Ioi.isOpenEmbedding_subtypeVal
  let : ChartedSpace ℝ Positive := he.singletonChartedSpace
  let : IsManifold 𝓘(ℝ,ℝ) ∞ Positive := he.isManifold_singleton
  apply ae_eq_of_integral_contMDiff_smul_eq 𝓘(ℝ,ℝ)
    ((Lp.memLp (embedding H)).locallyIntegrable (by norm_num)) (continuous_raw hh hi).locallyIntegrable
  intro g hg hc
  let G : core := ⟨fun x => (g x:ℂ),continuous_ofReal.comp hg.continuous,
    hc.comp_left (g:=Complex.ofReal) rfl⟩
  have hp := KLRangeSynthesis.pairing G h (integrable_pair G hh hi) H hH
  rw [L2.inner_def] at hp
  calc
    (∫x:Positive,g x • embedding H x ∂spatial)=
        ∫x:Positive,inner ℂ (toLp spatial G x) (embedding H x) ∂spatial := by
      apply integral_congr_ae
      filter_upwards [toLp_ae spatial G] with x hx
      rw [hx,RCLike.inner_apply]
      simp only [G,conj_ofReal,Complex.real_smul]
      ring
    _ = ∫x:Positive,starRingEnd ℂ (G.val x)*raw h x ∂spatial := hp
    _ = _ := by simp only [G,conj_ofReal,Complex.real_smul]

end DirichletWeylBound.KLDecaySynthesis
