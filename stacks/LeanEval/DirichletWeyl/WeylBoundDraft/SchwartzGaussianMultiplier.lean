module
public import LeanEval.DirichletWeyl.WeylBoundDraft.StripGaussianSchwartz

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.SchwartzGaussianMultiplier
open Complex Set

lemma norm_complex_gaussian (a : ℝ) (z : ℂ) :
    ‖Complex.exp (-(a:ℂ)*z^2)‖=Real.exp (-a*z.re^2+a*z.im^2) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re,pow_two]
  ring

/-- The literal real Gaussian, as a genuine Schwartz function. -/
def gaussian (a : ℝ) (ha : 0<a) : SchwartzMap ℝ ℂ :=
  StripGaussianSchwartz.of_weighted_strip (fun z=>Complex.exp (-(a:ℂ)*z^2))
    (fun z _=>(by fun_prop : Differentiable ℂ (fun w=>Complex.exp (-(a:ℂ)*w^2))).analyticAt z)
    (by
      intro N
      obtain ⟨C,hC,hc⟩ := StripGaussianSchwartz.weighted_gaussian_bound ha 0 N
      refine ⟨C*Real.exp a,by positivity,?_⟩
      intro z hz
      rw [norm_complex_gaussian]
      have hi : z.im^2≤1 := by nlinarith [sq_abs z.im,abs_nonneg z.im]
      calc
        _ ≤ (1+|z.re|)^N*Real.exp (-a*z.re^2+a) := by
          apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          nlinarith
        _ = ((1+|z.re|)^N*Real.exp (-a*z.re^2))*Real.exp a := by rw [Real.exp_add];ring
        _ ≤ C*Real.exp a := mul_le_mul_of_nonneg_right (by simpa only [zero_mul,add_zero] using hc z.re) (Real.exp_pos a).le)

lemma gaussian_apply (a : ℝ) (ha : 0<a) (u : ℝ) :
    gaussian a ha u=(Real.exp (-a*u^2):ℂ) := by
  change Complex.exp (-(a:ℂ)*(u:ℂ)^2)=_
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-- Multiplication by the actual Gaussian in physical logarithmic space. -/
def smooth (a : ℝ) (ha : 0<a) (g : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ :=
  SchwartzMap.smulLeftCLM ℂ (gaussian a ha) g

lemma smooth_apply (a : ℝ) (ha : 0<a) (g : SchwartzMap ℝ ℂ) (u : ℝ) :
    smooth a ha g u=(Real.exp (-a*u^2):ℂ)*g u := by
  rw [smooth,SchwartzMap.smulLeftCLM_apply_apply (gaussian a ha).hasTemperateGrowth,gaussian_apply,smul_eq_mul]

/-- Gaussian multiplication gives the actual one-sided exponential log bound needed by primitive summation. -/
lemma exponential_bound (a : ℝ) (ha : 0<a) (g : SchwartzMap ℝ ℂ) (b : ℝ) :
    ∃ C : ℝ,0≤C ∧ ∀u : ℝ,‖smooth a ha g u‖≤C*Real.exp (b*u) := by
  obtain ⟨D,hD,hd⟩ := StripGaussianSchwartz.weighted_gaussian_bound ha |b| 0
  let B := SchwartzMap.seminorm ℂ 0 0 g
  have hB : 0≤B := apply_nonneg _ _
  refine ⟨D*B,mul_nonneg hD hB,?_⟩
  intro u
  have hdom : Real.exp (-a*u^2-b*u)≤D := by
    apply (Real.exp_le_exp.mpr ?_).trans
      (by simpa only [pow_zero,one_mul] using hd u)
    have h := neg_le_abs (b*u)
    rw [abs_mul] at h
    linarith
  have he : Real.exp (-a*u^2)≤D*Real.exp (b*u) := by
    have h := mul_le_mul_of_nonneg_right hdom (Real.exp_pos (b*u)).le
    rw [←Real.exp_add,sub_add_cancel] at h
    exact h
  rw [smooth_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul he (g.norm_le_seminorm ℂ u) (norm_nonneg _) (by positivity)).trans_eq (by ring)

end DirichletWeylBound.SchwartzGaussianMultiplier
