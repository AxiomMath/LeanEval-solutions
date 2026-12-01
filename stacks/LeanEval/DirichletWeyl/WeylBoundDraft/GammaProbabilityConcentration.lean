module
public import LeanEval.DirichletWeyl.WeylBoundDraft.GammaProbabilityMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.GammaProbabilityCoefficient

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.GammaProbabilityConcentration
open Complex MeasureTheory Set Filter Metric GammaProbabilityKernel GammaProbabilityCoefficient
open scoped Topology

lemma eventually_parameter : ∀ᶠ e : ℝ in 𝓝[>] 0, 0<e ∧ e≤1 := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with e he
  exact ⟨he.1,he.2.le⟩

/-- The actual Gamma kernel tends uniformly to zero off every neighborhood of zero. -/
theorem tendsto_uniformly {u : Set ℝ} (hu : IsOpen u) (hzero : 0∈u) :
    TendstoUniformlyOn kappa 0 (𝓝[>] (0:ℝ)) uᶜ := by
  obtain ⟨d,hd,hdu⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds hzero)
  obtain ⟨C,hC,hbound⟩ := GammaProbabilityBounds.exists_uniform_shift_bound
  have ht : Tendsto (fun e => coefficient e*(C^2/d^2)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using tendsto_coefficient_zero.mul_const (C^2/d^2)
  refine tendstoUniformlyOn_iff.mpr (fun a ha => ?_)
  filter_upwards [eventually_parameter,(tendsto_order.mp ht).2 a ha] with e he hea v hv
  have hvd : d≤|v| := by
    by_contra h
    have : v∈ball (0:ℝ) d := by simpa [mem_ball,Real.dist_eq] using lt_of_not_ge h
    exact hv (hdu this)
  simp only [Pi.zero_apply,dist_zero_left,Real.norm_of_nonneg (nonneg he.1 v)]
  exact (uniform_kernel_away hC (hbound e he.1 he.2) he.1 hd hvd).trans_lt hea

/-- An integrable inverse-quadratic majorant controls the entire complement of a fixed ball. -/
lemma integral_tail_le {C e d : ℝ} (hC : 0<C) (hbound : Real.Gamma (e+1)≤C)
    (he : 0<e) (hd : 0<d) :
    (∫v in (ball (0:ℝ) d)ᶜ,kappa e v) ≤
      coefficient e*((C^2/d^2+C^2)*(∫v:ℝ,(1+v^2)⁻¹)) := by
  let B := coefficient e*(C^2/d^2+C^2)
  have hi : Integrable (fun v:ℝ => B*(1+v^2)⁻¹) := integrable_inv_one_add_sq.const_mul B
  calc
    (∫v in (ball (0:ℝ) d)ᶜ,kappa e v) ≤ ∫v in (ball (0:ℝ) d)ᶜ,B*(1+v^2)⁻¹ := by
      apply setIntegral_mono_on (integrable he).integrableOn hi.integrableOn isOpen_ball.measurableSet.compl
      intro v hv
      have hvd : d≤|v| := by simpa [mem_ball,Real.dist_eq] using hv
      have h := mul_le_mul_of_nonneg_left (uniform_norm_sq_tail hC hbound he hd hvd) (coefficient_pos he).le
      simpa only [kappa,B,mul_assoc] using h
    _ ≤ ∫v:ℝ,B*(1+v^2)⁻¹ := by
      apply setIntegral_le_integral hi
      exact Eventually.of_forall (fun v => by dsimp [B]; have := coefficient_pos he; positivity)
    _ = _ := by rw [integral_const_mul]; dsimp [B]; ring

/-- Tail probability tends to zero; no total-mass or distributional limit is assumed. -/
theorem tendsto_integral_tail {d : ℝ} (hd : 0<d) :
    Tendsto (fun e => ∫v in (ball (0:ℝ) d)ᶜ,kappa e v) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨C,hC,hbound⟩ := GammaProbabilityBounds.exists_uniform_shift_bound
  have ht : Tendsto (fun e => coefficient e*((C^2/d^2+C^2)*(∫v:ℝ,(1+v^2)⁻¹)))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by simpa using tendsto_coefficient_zero.mul_const _
  apply squeeze_zero' ?_ ?_ ht
  · filter_upwards [eventually_parameter] with e he
    exact integral_nonneg (fun v => nonneg he.1 v)
  · filter_upwards [eventually_parameter] with e he
    exact integral_tail_le hC (hbound e he.1 he.2) he.1 hd

lemma tendsto_integral_ball {d : ℝ} (hd : 0<d) :
    Tendsto (fun e => ∫v in ball (0:ℝ) d,kappa e v) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have ht := (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_integral_tail hd)
  simp only [sub_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_parameter] with e he
  have h := integral_add_compl (s := ball (0:ℝ) d) isOpen_ball.measurableSet (integrable he.1)
  rw [GammaProbabilityMass.integral he.1] at h
  exact (eq_sub_iff_add_eq.mpr h).symm

end DirichletWeylBound.GammaProbabilityConcentration
