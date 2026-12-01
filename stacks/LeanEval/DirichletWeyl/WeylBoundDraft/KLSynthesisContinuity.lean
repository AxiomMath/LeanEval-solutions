module

public import LeanEval.DirichletWeyl.WeylBoundDraft.KLCompactIsometry

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.KLSynthesisContinuity
open Complex MeasureTheory Set Filter
open scoped Topology

/-- Actual compact K packets are continuous on the positive spatial axis. -/
theorem continuousOn_packet {f : ℝ→ℂ} (hf : Continuous f) (hc : HasCompactSupport f) :
    ContinuousOn (KLPacketFubini.packet f) (Ioi 0) := by
  intro x hx
  have hK := (BesselK.hasDerivAt_K_x 0 hx).continuousAt.norm
  have hb : ∀ᶠ y in 𝓝 x, ‖BesselK.K 0 y‖≤‖BesselK.K 0 x‖+1 :=
    (hK.tendsto.eventually (gt_mem_nhds (lt_add_one _))).mono (fun _ h => h.le)
  have hp : ∀ᶠ y in 𝓝 x, 0<y := lt_mem_nhds hx
  have hnorm : Integrable (fun t : ℝ => ‖f t‖) := (hf.integrable_of_hasCompactSupport hc).norm
  apply ContinuousAt.continuousWithinAt
  change ContinuousAt (fun y => ∫t:ℝ,f t*BesselK.K (I*t) y) x
  apply continuousAt_of_dominated (bound:=fun t => ‖f t‖*(‖BesselK.K 0 x‖+1))
  · apply Eventually.of_forall
    intro y
    exact (hf.measurable.mul (KLSpatialKernel.measurable_K.comp
      (measurable_id.prodMk measurable_const))).aestronglyMeasurable
  · filter_upwards [hb,hp] with y hy hyp
    apply Eventually.of_forall
    intro t
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((KLSpatialKernel.norm_K_le_zero t hyp).trans hy) (norm_nonneg _)
  · exact hnorm.mul_const _
  · apply Eventually.of_forall
    intro t
    exact continuousAt_const.mul (BesselK.hasDerivAt_K_x (I*t) hx).continuousAt

/-- The conventional actual KL synthesis has genuine positive-axis continuity. -/
theorem continuousOn_synthesis {a b : ℝ} (ha : 0<a) {h : ℝ→ℂ}
    (hh : Continuous h) (hc : HasCompactSupport h) (hs : Function.support h⊆Icc a b) :
    ContinuousOn (KLCompactIsometry.synthesis h) (Ioi 0) := by
  have hp := (continuousOn_packet (KLSpectralPacketLimit.continuous_weighted hh)
    (KLSpectralPacketLimit.compact_weighted hc)).const_mul (2/Real.pi^2:ℂ)
  apply hp.congr
  intro x hx
  exact KLCompactIsometry.synthesis_eq_packet ha hs x

end DirichletWeylBound.KLSynthesisContinuity
