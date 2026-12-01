module
public import LeanEval.DirichletWeyl.WeylBoundDraft.SpectralCauchy
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.StripGaussianSchwartz
open Complex Set Filter
open scoped Topology SchwartzMap ContDiff

lemma gaussian_monomial_bound {a : ℝ} (ha : 0<a) (N : ℕ) :
    ∃C : ℝ,0≤C ∧ ∀x : ℝ,|x|^N*Real.exp (-a*x^2)≤C := by
  let f : ZeroAtInftyContinuousMap ℝ ℝ :=
    ⟨⟨fun x => |x|^N*Real.exp (-a*x^2),by fun_prop⟩,
      by simpa only [Real.rpow_natCast] using tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact ha (N:ℝ)⟩
  refine ⟨‖f.toBCF‖,norm_nonneg _,?_⟩
  intro x
  exact (le_abs_self _).trans (f.toBCF.norm_coe_le_norm x)

/-- Gaussian decay absorbs every polynomial weight and every fixed exponential growth. -/
lemma weighted_gaussian_bound {a : ℝ} (ha : 0<a) (b : ℝ) (N : ℕ) :
    ∃C : ℝ,0≤C ∧ ∀x : ℝ,(1+|x|)^N*Real.exp (-a*x^2+b*|x|)≤C := by
  obtain ⟨C0,hC0,h0⟩ := gaussian_monomial_bound (half_pos ha) 0
  obtain ⟨CN,hCN,hN⟩ := gaussian_monomial_bound (half_pos ha) N
  refine ⟨2^(N-1)*(C0+CN)*Real.exp (b^2/(2*a)),by positivity,?_⟩
  intro x
  have he : -a*x^2+b*|x|≤-(a/2)*x^2+b^2/(2*a) := by
    have h : (-a*x^2+b*|x|)-(-(a/2)*x^2)≤b^2/(2*a) := by
      apply (le_div_iff₀ (mul_pos (by norm_num) ha)).mpr
      have hh := sq_nonneg (a*|x|-b)
      rw [sub_sq,mul_pow,sq_abs] at hh
      nlinarith
    linarith
  have hp := add_pow_le (by norm_num : (0:ℝ)≤1) (abs_nonneg x) N
  simp only [one_pow] at hp
  calc
    _ ≤ 2^(N-1)*(1+|x|^N)*Real.exp (-(a/2)*x^2+b^2/(2*a)) :=
      mul_le_mul hp (Real.exp_le_exp.mpr he) (Real.exp_pos _).le (by positivity)
    _ = 2^(N-1)*(Real.exp (-(a/2)*x^2)+|x|^N*Real.exp (-(a/2)*x^2))*Real.exp (b^2/(2*a)) := by
      rw [Real.exp_add]; ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add (by simpa only [pow_zero,one_mul] using h0 x) (hN x)) (by positivity))
        (Real.exp_pos _).le

/-- Analytic functions with every weighted bound on a fixed strip restrict to Schwartz functions. -/
def of_weighted_strip (f : ℂ→ℂ)
    (hf : ∀z : ℂ,|z.im|<1→AnalyticAt ℂ f z)
    (hb : ∀N : ℕ,∃A : ℝ,0≤A ∧ ∀z : ℂ,|z.im|≤1→(1+|z.re|)^N*‖f z‖≤A) : 𝓢(ℝ,ℂ) where
  toFun t := f (t:ℂ)
  smooth' := by
    apply contDiff_of_differentiable_iteratedDeriv
    intro n hn t
    exact (SpectralCauchy.hasDerivAt_real_iteratedDeriv (fun t => hf (t:ℂ) (by simp)) n t).differentiableAt
  decay' N n := by
    obtain ⟨A,hA,hAb⟩ := hb N
    refine ⟨(n.factorial:ℝ)*(A*2^N)/(1/2:ℝ)^n,?_⟩
    intro t
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs,
      SpectralCauchy.iteratedDeriv_real_eq (fun t => hf (t:ℂ) (by simp))]
    have him {z : ℂ} (hz : z∈Metric.closedBall (t:ℂ) (1/2:ℝ)) : |z.im|<1 := by
      have hn : ‖z-(t:ℂ)‖≤1/2 := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hz
      have hi := Complex.abs_im_le_norm (z-(t:ℂ))
      simp only [sub_im,ofReal_im,sub_zero] at hi
      linarith
    have hc : DiffContOnCl ℂ f (Metric.ball (t:ℂ) (1/2:ℝ)) := by
      apply DifferentiableOn.diffContOnCl_ball (U:={z : ℂ | |z.im|<1})
      · exact fun z hz => (hf z hz).differentiableAt.differentiableWithinAt
      · exact fun z hz => him hz
    have hbound : ∀z∈Metric.sphere (t:ℂ) (1/2:ℝ),‖f z‖≤A*2^N/(1+|t|)^N := by
      intro z hz
      have hz' := Metric.sphere_subset_closedBall hz
      have hn : ‖z-(t:ℂ)‖≤1/2 := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hz'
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
    have hd' : ‖iteratedDeriv n f (t:ℂ)‖*(1+|t|)^N≤(n.factorial:ℝ)*(A*2^N)/(1/2:ℝ)^n := by
      apply (le_div_iff₀ (pow_pos (by positivity) N)).mp
      apply hd.trans_eq
      ring
    have hp := pow_le_pow_left₀ (abs_nonneg t) (by linarith : |t|≤1+|t|) N
    exact (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans (by simpa only [mul_comm] using hd')

lemma of_weighted_strip_apply (f : ℂ→ℂ) (hf) (hb) (t : ℝ) : of_weighted_strip f hf hb t=f (t:ℂ) := rfl

end DirichletWeylBound.StripGaussianSchwartz
