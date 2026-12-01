module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AngularGaussianWeights
public import LeanEval.DirichletWeyl.WeylBoundDraft.EvenSplitGaussianScaling
public import LeanEval.DirichletWeyl.WeylBoundDraft.GaussianLinearization
public import LeanEval.DirichletWeyl.WeylBoundDraft.SplitGaussianScaling

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AngularGaussianAsymptotic
open Complex MeasureTheory Filter AngularGaussianWeights LegendreODEProfiles
open scoped Topology

/-- Exact positive leading constant for the universal even angular Gaussian. -/
lemma even_limit (L : ℝ) :
    Tendsto (fun c : ℝ=>c⁻¹*Real.exp (1/(2*c^2))*evenWeight L (1/(4*Real.pi*c^2)))
      (𝓝[>] 0) (𝓝 (Real.sqrt Real.pi)) := by
  have hb (s : ℝ) : ‖U L s‖≤1*Real.exp ((2+|L|)*|s|) := by
    simpa only [one_mul] using (norm_fst_le (U L s,deriv (U L) s)).trans (U_bound L s)
  have H := EvenSplitGaussianScaling.tendsto (U_smooth L).continuous
    (by norm_num : (0:ℝ)≤1) (by positivity : 0≤2+|L|) hb
  simp only [(U_initial L).1,mul_one] at H
  change Tendsto (fun c : ℝ=>((c⁻¹*Real.exp (1/(2*c^2)):ℝ):ℂ)*
    ∫s : ℝ,(gaussian (1/(4*Real.pi*c^2)) s:ℂ)*U L s)
    (𝓝[>] 0) (𝓝 (Real.sqrt Real.pi:ℂ)) at H
  simp_rw [←evenWeight_coe] at H
  have Hr := Complex.continuous_re.continuousAt.tendsto.comp H
  simpa only [Function.comp_def,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using Hr

/-- Exact positive leading constant for the universal odd angular Gaussian. -/
lemma odd_limit (L : ℝ) :
    Tendsto (fun c : ℝ=>(c⁻¹)^3*Real.exp (1/(2*c^2))*oddWeight L (1/(4*Real.pi*c^2)))
      (𝓝[>] 0) (𝓝 (Real.sqrt Real.pi)) := by
  have hb (s : ℝ) : ‖deriv (V L) s‖≤1*Real.exp ((2+|L|)*|s|) := by
    simpa only [one_mul] using (norm_snd_le (V L s,deriv (V L) s)).trans (V_bound L s)
  have H := GaussianLinearization.tendsto ((V_smooth L).differentiable (by simp))
    (V_initial L).1 (by norm_num : (0:ℝ)≤1) (by positivity : 0≤2+|L|) hb
  simp only [(V_initial L).2,mul_one] at H
  have Hscaled : Tendsto (fun c : ℝ=>(((c⁻¹)^3*Real.exp (1/(2*c^2)):ℝ):ℂ)*
      ∫s : ℝ,(TernaryThetaRamifiedSplitPeriod.weight (1/(4*Real.pi*c^2)) s:ℂ)*V L s)
      (𝓝[>] 0) (𝓝 (Real.sqrt Real.pi:ℂ)) := by
    apply H.congr'
    filter_upwards [self_mem_nhdsWithin] with c hc
    exact (SplitGaussianScaling.integral_scaled (V L) hc).symm
  change Tendsto (fun c : ℝ=>(((c⁻¹)^3*Real.exp (1/(2*c^2)):ℝ):ℂ)*
      ∫s : ℝ,((2*s*gaussian (1/(4*Real.pi*c^2)) s:ℝ):ℂ)*V L s)
      (𝓝[>] 0) (𝓝 (Real.sqrt Real.pi:ℂ)) at Hscaled
  simp_rw [←oddWeight_coe] at Hscaled
  have Hr := Complex.continuous_re.continuousAt.tendsto.comp Hscaled
  simpa only [Function.comp_def,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using Hr

/-- Both actual universal angular factors have positive values at all sufficiently small
positive c in the exact v=1/(4*pi*c²) normalization. No global positivity assertion is needed. -/
lemma eventually_positive (L : ℝ) :
    ∀ᶠ c : ℝ in 𝓝[>] 0,
      0<evenWeight L (1/(4*Real.pi*c^2)) ∧ 0<oddWeight L (1/(4*Real.pi*c^2)) := by
  have he := (show Tendsto (fun _ : ℝ=>(0:ℝ)) (𝓝[>] 0) (𝓝 0) from tendsto_const_nhds).eventually_lt
    (even_limit L) (Real.sqrt_pos.mpr Real.pi_pos)
  have ho := (show Tendsto (fun _ : ℝ=>(0:ℝ)) (𝓝[>] 0) (𝓝 0) from tendsto_const_nhds).eventually_lt
    (odd_limit L) (Real.sqrt_pos.mpr Real.pi_pos)
  filter_upwards [self_mem_nhdsWithin,he,ho] with c hc hce hco
  have hc0 : 0<c := hc
  exact ⟨(mul_pos_iff_of_pos_left (by positivity : 0<c⁻¹*Real.exp (1/(2*c^2)))).mp hce,
    (mul_pos_iff_of_pos_left (by positivity : 0<(c⁻¹)^3*Real.exp (1/(2*c^2)))).mp hco⟩

lemma exists_positive (L : ℝ) : ∃v : ℝ,0<v ∧ 0<evenWeight L v ∧ 0<oddWeight L v := by
  have hp : ∀ᶠ c : ℝ in 𝓝[>] 0,0<c := self_mem_nhdsWithin
  obtain ⟨c,hc,he,ho⟩ := (hp.and (eventually_positive L)).exists
  have hc0 : 0<c := hc
  exact ⟨1/(4*Real.pi*c^2),by positivity,he,ho⟩

end DirichletWeylBound.AngularGaussianAsymptotic
