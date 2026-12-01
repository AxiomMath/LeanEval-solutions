module
public import LeanEval.DirichletWeyl.WeylBoundDraft.StripGaussianSchwartz

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.HalfStripSchwartz
open Complex Set Filter
open scoped Topology SchwartzMap ContDiff

/-- Analytic functions with every weighted bound on a fixed strip restrict to Schwartz functions. -/
def of_weighted_strip (f : ℂ→ℂ)
    (hf : ∀z : ℂ,|z.im|<(1/2:ℝ)→AnalyticAt ℂ f z)
    (hb : ∀N : ℕ,∃A : ℝ,0≤A ∧ ∀z : ℂ,|z.im|≤(1/2:ℝ)→(1+|z.re|)^N*‖f z‖≤A) : 𝓢(ℝ,ℂ) where
  toFun t := f (t:ℂ)
  smooth' := by
    apply contDiff_of_differentiable_iteratedDeriv
    intro n hn t
    exact (SpectralCauchy.hasDerivAt_real_iteratedDeriv (fun t => hf (t:ℂ) (by simp)) n t).differentiableAt
  decay' N n := by
    obtain ⟨A,hA,hAb⟩ := hb N
    refine ⟨(n.factorial:ℝ)*(A*2^N)/(1/4:ℝ)^n,?_⟩
    intro t
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs,
      SpectralCauchy.iteratedDeriv_real_eq (fun t => hf (t:ℂ) (by simp))]
    have him {z : ℂ} (hz : z∈Metric.closedBall (t:ℂ) (1/4:ℝ)) : |z.im|<(1/2:ℝ) := by
      have hn : ‖z-(t:ℂ)‖≤1/4 := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hz
      have hi := Complex.abs_im_le_norm (z-(t:ℂ))
      simp only [sub_im,ofReal_im,sub_zero] at hi
      linarith
    have hc : DiffContOnCl ℂ f (Metric.ball (t:ℂ) (1/4:ℝ)) := by
      apply DifferentiableOn.diffContOnCl_ball (U:={z : ℂ | |z.im|<(1/2:ℝ)})
      · exact fun z hz => (hf z hz).differentiableAt.differentiableWithinAt
      · exact fun z hz => him hz
    have hbound : ∀z∈Metric.sphere (t:ℂ) (1/4:ℝ),‖f z‖≤A*2^N/(1+|t|)^N := by
      intro z hz
      have hz' := Metric.sphere_subset_closedBall hz
      have hn : ‖z-(t:ℂ)‖≤1/4 := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hz'
      have hr := Complex.abs_re_le_norm (z-(t:ℂ))
      simp only [sub_re,ofReal_re] at hr
      have hh : 1+|t|≤2*(1+|z.re|) := by
        have h := abs_add_le (t-z.re) z.re
        rw [sub_add_cancel,abs_sub_comm] at h
        linarith [abs_nonneg z.re]
      apply (le_div_iff₀ (pow_pos (by positivity) N)).mpr
      have hp := pow_le_pow_left₀ (by positivity : (0:ℝ)≤1+|t|) hh N
      rw [mul_pow] at hp
      have h1 := mul_le_mul_of_nonneg_left hp (norm_nonneg (f z))
      have h2 := mul_le_mul_of_nonneg_left (hAb z (him hz').le) (pow_nonneg (by norm_num : (0:ℝ)≤2) N)
      nlinarith only [h1,h2]
    have hd := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (by norm_num) hc hbound
    have hd' : ‖iteratedDeriv n f (t:ℂ)‖*(1+|t|)^N≤(n.factorial:ℝ)*(A*2^N)/(1/4:ℝ)^n := by
      apply (le_div_iff₀ (pow_pos (by positivity) N)).mp
      apply hd.trans_eq
      ring
    have hp := pow_le_pow_left₀ (abs_nonneg t) (by linarith : |t|≤1+|t|) N
    exact (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans (by simpa only [mul_comm] using hd')

lemma of_weighted_strip_apply (f : ℂ→ℂ) (hf) (hb) (t : ℝ) : of_weighted_strip f hf hb t=f (t:ℂ) := rfl

end DirichletWeylBound.HalfStripSchwartz
