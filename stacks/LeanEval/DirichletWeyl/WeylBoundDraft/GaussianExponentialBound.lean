module
public import LeanEval.DirichletWeyl.WeylBoundDraft.StripGaussianSchwartz

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.GaussianExponentialBound
open MeasureTheory

lemma integrable_weight {d : ℝ} (hd : 0<d) (b : ℝ) (N : ℕ) :
    Integrable (fun t : ℝ=>(1+|t|)^N*Real.exp (b*|t|)*Real.exp (-d*t^2)) := by
  obtain ⟨C,hC,hb⟩ := StripGaussianSchwartz.weighted_gaussian_bound (half_pos hd) b N
  have hc : Continuous (fun t : ℝ=>(1+|t|)^N*Real.exp (b*|t|)*Real.exp (-d*t^2)) := by fun_prop
  apply ((integrable_exp_neg_mul_sq (half_pos hd)).const_mul C).mono' hc.aestronglyMeasurable
  filter_upwards [] with t
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  calc
    _=((1+|t|)^N*Real.exp (-(d/2)*t^2+b*|t|))*Real.exp (-(d/2)*t^2) := by
      rw [mul_assoc,mul_assoc,←Real.exp_add,←Real.exp_add];congr 2;ring
    _≤C*Real.exp (-(d/2)*t^2) := mul_le_mul_of_nonneg_right (hb t) (Real.exp_pos _).le

lemma shifted_bound {F : ℝ→ℂ} {C b R : ℝ} {N : ℕ}
    (hC : 0≤C) (hb : 0≤b) (hR : 0≤R)
    (hF : ∀t,‖F t‖≤C*((1+|t|)^N*Real.exp (b*|t|))) :
    ∃D : ℝ,0≤D ∧ ∀c v u : ℝ,0≤c→c≤1→|v|≤R→
      Real.exp (-u^2)*‖F (v+2*c*u)‖≤D*Real.exp (-(1/2:ℝ)*u^2) := by
  obtain ⟨K,hK,hk⟩ := StripGaussianSchwartz.weighted_gaussian_bound (by norm_num : (0:ℝ)<1/2) (2*b) N
  refine ⟨C*(R+2)^N*Real.exp (b*R)*K,by positivity,?_⟩
  intro c v u hc hc1 hv
  have harg : |v+2*c*u|≤R+2*|u| := by
    calc
      _≤|v|+|2*c*u| := abs_add_le _ _
      _≤R+2*|u| := by rw [abs_mul,abs_of_nonneg (by positivity : 0≤2*c)];nlinarith [abs_nonneg u]
  have hp : (1+|v+2*c*u|)^N≤(R+2)^N*(1+|u|)^N := by
    rw [←mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    nlinarith [abs_nonneg u,mul_nonneg hR (abs_nonneg u)]
  have he : Real.exp (b*|v+2*c*u|)≤Real.exp (b*R)*Real.exp ((2*b)*|u|) := by
    rw [←Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  calc
    _≤Real.exp (-u^2)*(C*(((R+2)^N*(1+|u|)^N)*(Real.exp (b*R)*Real.exp ((2*b)*|u|)))) := by
      apply mul_le_mul_of_nonneg_left ((hF _).trans _) (Real.exp_pos _).le
      exact mul_le_mul_of_nonneg_left (mul_le_mul hp he (Real.exp_pos _).le (by positivity)) hC
    _=(C*(R+2)^N*Real.exp (b*R))*((1+|u|)^N*Real.exp (-(1/2:ℝ)*u^2+(2*b)*|u|))*Real.exp (-(1/2:ℝ)*u^2) := by
      rw [Real.exp_add]
      have heq : Real.exp (-u^2)=Real.exp (-(1/2:ℝ)*u^2)*Real.exp (-(1/2:ℝ)*u^2) := by
        rw [←Real.exp_add];congr 1;ring
      rw [heq];ring
    _≤_ := by gcongr;exact hk u

end DirichletWeylBound.GaussianExponentialBound
