module
public import Mathlib.Analysis.Complex.Liouville

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.ComplexIntegralHolomorphy
open Complex MeasureTheory Set Filter Metric
open scoped Topology
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Measurability of the parameter derivative follows from actual difference quotients. -/
lemma measurable_derivative (F : ℂ → α → ℂ) (hF : ∀ z, AEStronglyMeasurable (F z) μ)
    (z : ℂ) (hd : ∀ᵐ a ∂μ, DifferentiableAt ℂ (fun w => F w a) z) :
    AEStronglyMeasurable (fun a => deriv (fun w => F w a) z) μ := by
  apply aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0:ℂ))
    (f := fun t a => t⁻¹ • (F (z+t) a-F z a))
  · intro t
    exact ((hF (z+t)).sub (hF z)).const_smul (t⁻¹ : ℂ)
  · exact hd.mono (fun a ha => ha.hasDerivAt.tendsto_slope_zero)

/-- Cauchy's estimate supplies derivative domination from an integrable bound on a genuine spectral disc. -/
theorem hasDerivAt_integral (F : ℂ → α → ℂ) (hF : ∀ z, AEStronglyMeasurable (F z) μ)
    {D : Set ℂ} (hD : IsOpen D) {z : ℂ} {R : ℝ} (hR : 0<R)
    (hdisc : closedBall z (2*R) ⊆ D)
    (hd : ∀ᵐ a ∂μ, DifferentiableOn ℂ (fun w => F w a) D)
    (B : α → ℝ) (hB : Integrable B μ)
    (hb : ∀ᵐ a ∂μ, ∀ w∈closedBall z (2*R), ‖F w a‖≤B a) :
    HasDerivAt (fun w => ∫ a, F w a ∂μ) (∫ a, deriv (fun w => F w a) z ∂μ) z := by
  have hz : z∈D := hdisc (mem_closedBall_self (by positivity))
  have hzd : ∀ᵐ a ∂μ, DifferentiableAt ℂ (fun w => F w a) z :=
    hd.mono (fun a ha => ha.differentiableAt (hD.mem_nhds hz))
  have hi : Integrable (F z) μ := hB.mono' (hF z)
    (hb.mono (fun a ha => ha z (mem_closedBall_self (by positivity))))
  have hbound : ∀ᵐ a ∂μ, ∀ w∈ball z R, ‖deriv (fun u => F u a) w‖≤B a/R := by
    filter_upwards [hd,hb] with a ha hba w hw
    have hsub : closedBall w R ⊆ closedBall z (2*R) :=
      closedBall_subset_closedBall' (by have := mem_ball.mp hw; linarith)
    exact norm_deriv_le_of_forall_mem_sphere_norm_le hR
      (ha.diffContOnCl_ball (hsub.trans hdisc))
      (fun u hu => hba u (hsub (sphere_subset_closedBall hu)))
  have hderiv : ∀ᵐ a ∂μ, ∀ w∈ball z R,
      HasDerivAt (fun u => F u a) (deriv (fun u => F u a) w) w := by
    filter_upwards [hd] with a ha w hw
    apply (ha.differentiableAt (hD.mem_nhds (hdisc ?_))).hasDerivAt
    exact (closedBall_subset_closedBall (by linarith : R≤2*R)) (ball_subset_closedBall hw)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (ball_mem_nhds z hR) (Eventually.of_forall hF) hi (measurable_derivative F hF z hzd)
    hbound (hB.div_const R) hderiv).2

/-- Holomorphy under the integral is derived from compact spectral bounds, without assuming differentiability of the integral. -/
theorem analyticOnNhd_integral (F : ℂ → α → ℂ) (hF : ∀ z, AEStronglyMeasurable (F z) μ)
    {D : Set ℂ} (hD : IsOpen D)
    (hd : ∀ᵐ a ∂μ, DifferentiableOn ℂ (fun w => F w a) D)
    (hb : ∀ K : Set ℂ, IsCompact K → K⊆D →
      ∃ B : α → ℝ, Integrable B μ ∧ ∀ᵐ a ∂μ, ∀ w∈K, ‖F w a‖≤B a) :
    AnalyticOnNhd ℂ (fun w => ∫ a, F w a ∂μ) D := by
  apply DifferentiableOn.analyticOnNhd _ hD
  intro z hz
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp hD z hz
  have hdisc : closedBall z (2*(r/3)) ⊆ D :=
    (closedBall_subset_ball (by linarith : 2*(r/3)<r)).trans hsub
  obtain ⟨B,hB,hbound⟩ := hb _ (isCompact_closedBall z (2*(r/3))) hdisc
  exact (hasDerivAt_integral F hF hD (by positivity : 0<r/3) hdisc hd B hB hbound).differentiableAt.differentiableWithinAt

end DirichletWeylBound.ComplexIntegralHolomorphy
