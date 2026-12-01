module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GaussianSecondMoment

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.GaussianConstantConcentration
open Complex MeasureTheory Set Filter
open scoped Topology

/-- Uniform Gaussian majorant for an exponentially bounded continuous profile. -/
lemma integrand_bound {f : ℝ→ℂ} {C B : ℝ} (hC : 0≤C) (hB : 0≤B)
    (hb : ∀x,‖f x‖≤C*Real.exp (B*|x|)) {c : ℝ} (hc : 0<c) (hc1 : c≤1) (x : ℝ) :
    ‖(Real.exp (-x^2):ℂ)*f (c*x)‖≤
      (C*Real.exp (B^2/2))*Real.exp (-(1/2:ℝ)*x^2) := by
  have hx : |c*x|≤|x| := by
    rw [abs_mul,abs_of_pos hc]
    exact mul_le_of_le_one_left (abs_nonneg _) hc1
  have he : Real.exp (-x^2+B*|x|)≤Real.exp (B^2/2)*Real.exp (-(1/2:ℝ)*x^2) := by
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg (|x|-B),sq_abs x]
  calc
    _≤Real.exp (-x^2)*(C*Real.exp (B*|c*x|)) := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hb (c*x)) (Real.exp_nonneg _)
    _≤Real.exp (-x^2)*(C*Real.exp (B*|x|)) := by gcongr
    _=C*Real.exp (-x^2+B*|x|) := by rw [Real.exp_add];ring
    _≤C*(Real.exp (B^2/2)*Real.exp (-(1/2:ℝ)*x^2)) :=
      mul_le_mul_of_nonneg_left he hC
    _=_ := by ring

/-- Zeroth-order Gaussian concentration at the actual profile value, with an exponential envelope. -/
theorem tendsto {f : ℝ→ℂ} (hf : Continuous f) {C B : ℝ}
    (hC : 0≤C) (hB : 0≤B) (hb : ∀x,‖f x‖≤C*Real.exp (B*|x|)) :
    Tendsto (fun c : ℝ=>∫x : ℝ,(Real.exp (-x^2):ℂ)*f (c*x)) (𝓝[>] 0)
      (𝓝 ((Real.sqrt Real.pi:ℂ)*f 0)) := by
  have hpt (x : ℝ) : Tendsto (fun c : ℝ=>(Real.exp (-x^2):ℂ)*f (c*x)) (𝓝[>] 0)
      (𝓝 ((Real.exp (-x^2):ℂ)*f 0)) := by
    have H : Tendsto (fun c : ℝ=>c*x) (𝓝[>] 0) (𝓝 0) := by
      have H0 : Tendsto (fun c : ℝ=>c) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
      simpa using H0.mul_const x
    exact (hf.continuousAt.tendsto.comp H).const_mul _
  have H := tendsto_integral_filter_of_dominated_convergence
    (fun x : ℝ=>(C*Real.exp (B^2/2))*Real.exp (-(1/2:ℝ)*x^2))
    (Filter.Eventually.of_forall (fun c=>show AEStronglyMeasurable
      (fun x : ℝ=>(Real.exp (-x^2):ℂ)*f (c*x)) from by
        apply Continuous.aestronglyMeasurable
        fun_prop))
    (show ∀ᶠ c : ℝ in 𝓝[>] 0,∀ᵐ x : ℝ,‖(Real.exp (-x^2):ℂ)*f (c*x)‖≤
      (C*Real.exp (B^2/2))*Real.exp (-(1/2:ℝ)*x^2) from by
      filter_upwards [self_mem_nhdsWithin,(eventually_le_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with c hc hc1
      exact ae_of_all _ (integrand_bound hC hB hb hc hc1))
    ((integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/2)).const_mul _)
    (ae_of_all _ hpt)
  have hg : (∫x : ℝ,(Real.exp (-x^2):ℂ)*f 0)=(Real.sqrt Real.pi:ℂ)*f 0 := by
    rw [integral_mul_const,integral_complex_ofReal]
    congr 2
    simpa using (integral_gaussian (1:ℝ))
  simpa only [hg] using H

end DirichletWeylBound.GaussianConstantConcentration
