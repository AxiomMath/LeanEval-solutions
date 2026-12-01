module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AngularGaussianAsymptotic

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AngularGaussianPositiveHeight
open Filter Set AngularGaussianWeights
open scoped Topology

/-- Both universal angular factors are positive at arbitrarily large actual heights. -/
lemma exists_above (L H : ℝ) :
    ∃v : ℝ,H<v ∧ 0<v ∧ 0<evenWeight L v ∧ 0<oddWeight L v := by
  have ht : Tendsto (fun c : ℝ=>4*Real.pi*c^2) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : Tendsto (fun c : ℝ=>c) (𝓝[>] 0) (𝓝 (0:ℝ)) := tendsto_id.mono_left nhdsWithin_le_nhds
      have h := (show Tendsto (fun _ : ℝ=>4*Real.pi) (𝓝[>] 0) (𝓝 (4*Real.pi)) from tendsto_const_nhds).mul (hc.pow 2)
      simpa only [zero_pow (by norm_num : (2:ℕ)≠0),mul_zero] using
        (h : Tendsto (fun c : ℝ=>4*Real.pi*c^2) (𝓝[>] 0) (𝓝 (4*Real.pi*0^2)))
    · filter_upwards [self_mem_nhdsWithin] with c hc
      change 0<4*Real.pi*c^2
      have hc0 : 0<c := hc
      positivity
  have hi : Tendsto (fun c : ℝ=>1/(4*Real.pi*c^2)) (𝓝[>] 0) atTop := by
    simpa only [one_div,Function.comp_def] using (tendsto_inv_nhdsGT_zero (𝕜:=ℝ)).comp ht
  obtain ⟨c,hc,hH,he,ho⟩ := ((show ∀ᶠ c : ℝ in 𝓝[>] 0,0<c from self_mem_nhdsWithin).and
    ((hi.eventually (eventually_gt_atTop H)).and (AngularGaussianAsymptotic.eventually_positive L))).exists
  exact ⟨1/(4*Real.pi*c^2),hH,by positivity,he,ho⟩

end DirichletWeylBound.AngularGaussianPositiveHeight
