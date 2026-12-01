module
public import LeanEval.DirichletWeyl.WeylBoundDraft.LegendreODEProfileSymmetry
public import LeanEval.DirichletWeyl.WeylBoundDraft.GaussianExponentialBound

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.AngularGaussianWeights
open Complex MeasureTheory LegendreODEProfiles LegendreODEProfileSymmetry

/-- The exact original even Gaussian on the slanted-ray coordinate. -/
def gaussian (v s : ℝ) : ℝ := Real.exp (-(2*Real.pi*v)*(1+2*s^2))

lemma gaussian_pos (v s : ℝ) : 0<gaussian v s := Real.exp_pos _

lemma gaussian_factor (v s : ℝ) :
    gaussian v s=Real.exp (-(2*Real.pi*v))*Real.exp (-(4*Real.pi*v)*s^2) := by
  rw [gaussian,←Real.exp_add]
  congr 1
  ring

/-- Polynomial-exponential growth is dominated by the actual Gaussian at every positive v. -/
lemma integrable_product {F : ℝ→ℂ} (hF : Continuous F) {C b : ℝ} {N : ℕ}
    (hbound : ∀s,‖F s‖≤C*((1+|s|)^N*Real.exp (b*|s|))) {v : ℝ} (hv : 0<v) :
    Integrable (fun s : ℝ=>(gaussian v s:ℂ)*F s) := by
  have hg : Continuous (gaussian v) := by unfold gaussian;fun_prop
  apply ((GaussianExponentialBound.integrable_weight (by positivity : 0<4*Real.pi*v) b N).const_mul (C*Real.exp (-(2*Real.pi*v)))).mono' ((Complex.continuous_ofReal.comp hg).mul hF).aestronglyMeasurable
  filter_upwards [] with s
  dsimp only [Pi.mul_apply,Function.comp_def]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (gaussian_pos v s)]
  calc
    _≤gaussian v s*(C*((1+|s|)^N*Real.exp (b*|s|))) :=
      mul_le_mul_of_nonneg_left (hbound s) (gaussian_pos v s).le
    _=_ := by rw [gaussian_factor];ring

lemma even_integrable (L : ℝ) {v : ℝ} (hv : 0<v) :
    Integrable (fun s : ℝ=>(gaussian v s:ℂ)*U L s) := by
  apply integrable_product (U_smooth L).continuous (C:=1) (b:=2+|L|) (N:=0) _ hv
  intro s
  simpa only [pow_zero,one_mul] using (norm_fst_le (U L s,deriv (U L) s)).trans (U_bound L s)

lemma odd_integrable (L : ℝ) {v : ℝ} (hv : 0<v) :
    Integrable (fun s : ℝ=>((2*s*gaussian v s:ℝ):ℂ)*V L s) := by
  have hc : Continuous (fun s : ℝ=>(2*s:ℂ)*V L s) := by
    have := (V_smooth L).continuous
    fun_prop
  have hb (s : ℝ) : ‖(2*s:ℂ)*V L s‖≤2*((1+|s|)^1*Real.exp ((2+|L|)*|s|)) := by
    have H := (norm_fst_le (V L s,deriv (V L) s)).trans (V_bound L s)
    simp only [norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,pow_one]
    calc
      _≤(2*|s|)*Real.exp ((2+|L|)*|s|) := mul_le_mul_of_nonneg_left H (by positivity)
      _≤_ := by nlinarith [Real.exp_pos ((2+|L|)*|s|)]
  convert integrable_product hc hb hv using 1
  funext s
  simp only [Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

/-- Universal real even angular factor. No positivity of this integral is assumed. -/
def evenWeight (L v : ℝ) : ℝ := ∫s : ℝ,gaussian v s*(U L s).re

/-- Universal real odd angular factor. No positivity of this integral is assumed. -/
def oddWeight (L v : ℝ) : ℝ := ∫s : ℝ,2*s*gaussian v s*(V L s).re

lemma even_real_integrable (L : ℝ) {v : ℝ} (hv : 0<v) :
    Integrable (fun s : ℝ=>gaussian v s*(U L s).re) := by
  simpa only [RCLike.re_to_complex,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    using (even_integrable L hv).re

lemma odd_real_integrable (L : ℝ) {v : ℝ} (hv : 0<v) :
    Integrable (fun s : ℝ=>2*s*gaussian v s*(V L s).re) := by
  simpa only [RCLike.re_to_complex,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    using (odd_integrable L hv).re

lemma evenWeight_coe (L v : ℝ) :
    (evenWeight L v:ℂ)=∫s : ℝ,(gaussian v s:ℂ)*U L s := by
  rw [evenWeight,←integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [] with s
  rw [Complex.ofReal_mul]
  congr 1
  apply Complex.ext
  · simp
  · simpa only [Complex.ofReal_im] using (U_real L s).symm

lemma oddWeight_coe (L v : ℝ) :
    (oddWeight L v:ℂ)=∫s : ℝ,((2*s*gaussian v s:ℝ):ℂ)*V L s := by
  rw [oddWeight,←integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [] with s
  rw [Complex.ofReal_mul]
  congr 1
  apply Complex.ext
  · simp
  · simpa only [Complex.ofReal_im] using (V_real L s).symm

end DirichletWeylBound.AngularGaussianWeights
