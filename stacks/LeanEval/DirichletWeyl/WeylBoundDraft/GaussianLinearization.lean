module
public import LeanEval.DirichletWeyl.WeylBoundDraft.GaussianSecondMoment

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.GaussianLinearization
open Complex MeasureTheory Set Filter
open scoped Topology

lemma increment_bound {f : ℝ→ℂ} (hf : Differentiable ℝ f) {C B : ℝ}
    (hC : 0≤C) (hB : 0≤B) (hb : ∀x,‖deriv f x‖≤C*Real.exp (B*|x|)) (x : ℝ) :
    ‖f x-f 0‖≤C*Real.exp (B*|x|)*|x| := by
  have H := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun y (_ : y∈Icc (-|x|) |x|)=>hf y)
    (fun y (hy : y∈Icc (-|x|) |x|)=>(hb y).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mpr hy) hB)) hC))
    (convex_Icc (-|x|) |x|) (show (0:ℝ)∈Icc (-|x|) |x| by constructor <;> linarith [abs_nonneg x])
    (show x∈Icc (-|x|) |x| from ⟨neg_abs_le x,le_abs_self x⟩)
  simpa only [sub_zero,Real.norm_eq_abs] using H

lemma quotient_bound {f : ℝ→ℂ} (hf : Differentiable ℝ f) (hf0 : f 0=0) {C B : ℝ}
    (hC : 0≤C) (hB : 0≤B) (hb : ∀x,‖deriv f x‖≤C*Real.exp (B*|x|))
    {c : ℝ} (hc : 0<c) (hc1 : c≤1) (x : ℝ) :
    ‖f (c*x)/(c:ℂ)‖≤C*Real.exp (B*|x|)*|x| := by
  have H := increment_bound hf hC hB hb (c*x)
  rw [hf0,sub_zero,abs_mul,abs_of_pos hc] at H
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc]
  apply (div_le_iff₀ hc).mpr
  have hx : c*|x|≤|x| := mul_le_of_le_one_left (abs_nonneg _) hc1
  calc
    _≤C*Real.exp (B*(c*|x|))*(c*|x|) := H
    _≤C*Real.exp (B*|x|)*(c*|x|) := by gcongr
    _=(C*Real.exp (B*|x|)*|x|)*c := by ring

lemma integrand_bound {f : ℝ→ℂ} (hf : Differentiable ℝ f) (hf0 : f 0=0) {C B : ℝ}
    (hC : 0≤C) (hB : 0≤B) (hb : ∀x,‖deriv f x‖≤C*Real.exp (B*|x|))
    {c : ℝ} (hc : 0<c) (hc1 : c≤1) (x : ℝ) :
    ‖((2*x*Real.exp (-x^2):ℝ):ℂ)*(f (c*x)/(c:ℂ))‖≤
      (2*C*Real.exp (B^2/2))*(x^2*Real.exp (-(1/2:ℝ)*x^2)) := by
  have H := quotient_bound hf hf0 hC hB hb hc hc1 x
  have hexp : Real.exp (-x^2+B*|x|)≤Real.exp (B^2/2)*Real.exp (-(1/2:ℝ)*x^2) := by
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg (|x|-B),sq_abs x]
  calc
    _≤(2*|x| *Real.exp (-x^2))*(C*Real.exp (B*|x|)*|x|) := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_mul,
        abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left H (by positivity)
    _=(2*C*x^2)*Real.exp (-x^2+B*|x|) := by
      rw [Real.exp_add]
      calc
        _=(2*C*|x|^2)*(Real.exp (-x^2)*Real.exp (B*|x|)) := by ring
        _=_ := by rw [sq_abs]
    _≤(2*C*x^2)*(Real.exp (B^2/2)*Real.exp (-(1/2:ℝ)*x^2)) :=
      mul_le_mul_of_nonneg_left hexp (by positivity)
    _=_ := by ring

/-- The genuine odd Gaussian transform detects the actual first derivative at the origin. -/
lemma tendsto {f : ℝ→ℂ} (hf : Differentiable ℝ f) (hf0 : f 0=0) {C B : ℝ}
    (hC : 0≤C) (hB : 0≤B) (hb : ∀x,‖deriv f x‖≤C*Real.exp (B*|x|)) :
    Tendsto (fun c : ℝ=>∫x : ℝ,((2*x*Real.exp (-x^2):ℝ):ℂ)*(f (c*x)/(c:ℂ))) (𝓝[>] 0)
      (𝓝 ((Real.sqrt Real.pi:ℂ)*deriv f 0)) := by
  let g : ℝ→ℂ := fun x=>((2*x*Real.exp (-x^2):ℝ):ℂ)*((x:ℂ)*deriv f 0)
  have hpt (x : ℝ) : Tendsto (fun c : ℝ=>((2*x*Real.exp (-x^2):ℝ):ℂ)*(f (c*x)/(c:ℂ)))
      (𝓝[>] 0) (𝓝 (g x)) := by
    have Hd0 : HasDerivAt f (deriv f 0) (0*x) := by
      simpa only [zero_mul] using (hf 0).hasDerivAt
    have Hd : HasDerivAt (fun c : ℝ=>f (c*x)) ((x:ℂ)*deriv f 0) 0 := by
      have H := Hd0.scomp 0 ((hasDerivAt_id (0:ℝ)).mul_const x)
      simpa only [Function.comp_def,id_eq,one_mul,Complex.real_smul] using! H
    have H := Hd.tendsto_slope_zero_right
    simp only [zero_add,zero_mul,hf0,sub_zero,Complex.real_smul,Complex.ofReal_inv] at H
    have heq : (fun c : ℝ=>(c:ℂ)⁻¹*f (c*x))=(fun c : ℝ=>f (c*x)/(c:ℂ)) := by
      funext c
      rw [div_eq_mul_inv,mul_comm]
    rw [heq] at H
    exact H.const_mul _
  have hfc := hf.continuous
  have H := tendsto_integral_filter_of_dominated_convergence
    (fun x : ℝ=>(2*C*Real.exp (B^2/2))*(x^2*Real.exp (-(1/2:ℝ)*x^2)))
    (Filter.Eventually.of_forall (fun c=>show AEStronglyMeasurable
      (fun x : ℝ=>((2*x*Real.exp (-x^2):ℝ):ℂ)*(f (c*x)/(c:ℂ))) from by
        apply Continuous.aestronglyMeasurable
        fun_prop))
    (show ∀ᶠ c : ℝ in 𝓝[>] 0,∀ᵐ x : ℝ,‖((2*x*Real.exp (-x^2):ℝ):ℂ)*(f (c*x)/(c:ℂ))‖≤
      (2*C*Real.exp (B^2/2))*(x^2*Real.exp (-(1/2:ℝ)*x^2)) from by
      filter_upwards [self_mem_nhdsWithin,(eventually_le_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with c hc hc1
      exact ae_of_all _ (integrand_bound hf hf0 hC hB hb hc hc1))
    ((GaussianSecondMoment.integrable_pow (by norm_num : (0:ℝ)<1/2) 2).const_mul _)
    (ae_of_all _ hpt)
  have hg : (∫x : ℝ,g x)=(Real.sqrt Real.pi:ℂ)*deriv f 0 := by
    have heq : g=(fun x : ℝ=>((2*(x^2*Real.exp (-x^2)):ℝ):ℂ)*deriv f 0) := by
      funext x
      dsimp only [g]
      push_cast
      ring
    rw [heq,integral_mul_const,integral_complex_ofReal,integral_const_mul]
    have hgauss := GaussianSecondMoment.second (by norm_num : (0:ℝ)<1)
    simp only [neg_mul,one_mul,mul_one,div_one] at hgauss
    rw [hgauss]
    push_cast
    ring
  simpa only [hg] using H

end DirichletWeylBound.GaussianLinearization
