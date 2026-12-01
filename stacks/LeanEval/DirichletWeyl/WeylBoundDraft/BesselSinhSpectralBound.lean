module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselSinhRegularized
public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselSinhArithmetic

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory Filter
open scoped Topology
namespace DirichletWeylBound.BesselSinhSpectralBound

def multiplier (θ x t : ℝ) : ℂ :=
  (Real.cosh (2*t*θ) : ℂ)*BesselK.K (I*(2*t : ℝ)) x*(Real.tanh (Real.pi*t) : ℂ)

def boundConstant (x : ℝ) : ℝ := 2*(Real.exp 1*Real.sqrt Real.pi)*x^(-(1/2 : ℝ))

lemma boundConstant_pos {x : ℝ} (hx : 0<x) : 0<boundConstant x := by unfold boundConstant; positivity

lemma cosh_le_exp (t : ℝ) {θ : ℝ} (hθ : 0≤θ) (hθ' : θ≤Real.pi/2) :
    Real.cosh (2*t*θ)≤Real.exp (Real.pi*|t|) := by
  apply (BesselK.cosh_le_exp_abs _).trans
  apply Real.exp_le_exp.mpr
  rw [abs_mul,abs_mul,abs_of_nonneg hθ]
  norm_num
  nlinarith [abs_nonneg t,mul_le_mul_of_nonneg_right hθ' (abs_nonneg t)]

/-- Uniform spectral domination up to the actual rotation boundary. -/
lemma norm_multiplier_le {x θ : ℝ} (hx : 0<x) (hθ : 0≤θ) (hθ' : θ≤Real.pi/2) (t : ℝ) :
    ‖multiplier θ x t‖≤boundConstant x*(1+|t|) := by
  have hk := BesselKOrderDecay.norm_K_imaginary_le (2*t) hx
  have he := BesselSinhArithmetic.exp_cancel t
  have hp := BesselSinhArithmetic.halfPower_le t
  rw [multiplier,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (Real.cosh_pos _)]
  calc
    _ ≤ Real.exp (Real.pi*|t|)*((Real.exp 1*Real.sqrt Real.pi)*x^(-(1/2 : ℝ))*(1+|2*t|)^(1/2 : ℝ)*Real.exp (-Real.pi*|2*t|/2))*1 := by
      gcongr
      · exact cosh_le_exp t hθ hθ'
      · exact (Real.abs_tanh_lt_one _).le
    _ = (Real.exp 1*Real.sqrt Real.pi)*x^(-(1/2 : ℝ))*(1+|2*t|)^(1/2 : ℝ) := by
      rw [mul_one]
      calc
        _ = ((Real.exp 1*Real.sqrt Real.pi)*x^(-(1/2 : ℝ))*(1+|2*t|)^(1/2 : ℝ))*(Real.exp (-Real.pi*|2*t|/2)*Real.exp (Real.pi*|t|)) := by ring
        _ = _ := by rw [he,mul_one]
    _ ≤ (Real.exp 1*Real.sqrt Real.pi)*x^(-(1/2 : ℝ))*(2*(1+|t|)) := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by unfold boundConstant; ring

lemma continuous_multiplier {x : ℝ} (hx : 0<x) (θ : ℝ) : Continuous (multiplier θ x) := by
  unfold multiplier
  have hk : Continuous (fun t : ℝ => BesselK.K (I*(2*t : ℝ)) x) :=
    (BesselK.differentiable_K_order hx).continuous.comp (by fun_prop)
  have ht : Continuous (fun t : ℝ => (Real.tanh (Real.pi*t) : ℂ)) := by
    simp only [Real.tanh_eq_sinh_div_cosh]
    apply Complex.continuous_ofReal.comp
    exact Continuous.div (by fun_prop) (by fun_prop) (fun t => (Real.cosh_pos _).ne')
  have hc : Continuous (fun t : ℝ => (Real.cosh (2*t*θ) : ℂ)) := by fun_prop
  exact (hc.mul hk).mul ht

lemma multiplier_boundary (x t : ℝ) : multiplier (Real.pi/2) x t=
    BesselK.K (I*(2*t : ℝ)) x*(Real.sinh (Real.pi*t) : ℂ) := by
  rw [multiplier,show 2*t*(Real.pi/2)=Real.pi*t by ring,Real.tanh_eq_sinh_div_cosh]
  rw [Complex.ofReal_div]
  have hc : (Real.cosh (Real.pi*t) : ℂ)≠0 := Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
  rw [div_eq_mul_inv]
  calc
    _ = (BesselK.K (I*(2*t : ℝ)) x*(Real.sinh (Real.pi*t) : ℂ))*
      ((Real.cosh (Real.pi*t) : ℂ)*(Real.cosh (Real.pi*t) : ℂ)⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hc,mul_one]

lemma tendsto_multiplier (x t : ℝ) : Tendsto (fun θ : ℝ => multiplier θ x t)
    (𝓝[<] (Real.pi/2)) (𝓝 (BesselK.K (I*(2*t : ℝ)) x*(Real.sinh (Real.pi*t) : ℂ))) := by
  have hc0 : Continuous (fun θ : ℝ => (Real.cosh (2*t*θ) : ℂ)) := by fun_prop
  have hc : Continuous (fun θ : ℝ => multiplier θ x t) :=
    (hc0.mul continuous_const).mul continuous_const
  rw [←multiplier_boundary]
  exact (hc.tendsto (Real.pi/2)).mono_left nhdsWithin_le_nhds

end DirichletWeylBound.BesselSinhSpectralBound
