module
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.Prod

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.LogCoshPolynomialBound
open Real MeasureTheory

lemma abs_le_log_cosh (u : ℝ) : |u|≤log 2+log (cosh u) := by
  have he : exp |u|≤2*cosh u := by
    rw [cosh_eq]
    by_cases hu : 0≤u
    · rw [abs_of_nonneg hu]
      linarith [exp_pos (-u)]
    · rw [abs_of_neg (lt_of_not_ge hu)]
      linarith [exp_pos u]
  have h := log_le_log (exp_pos _) he
  rwa [log_exp,log_mul (by norm_num) (cosh_pos u).ne'] at h

/-- Linear growth of log(cosh) transfers logarithmic decay to horizontal hyperbolic decay. -/
lemma height_control (A r u : ℝ) :
    1+|u|≤(1+2*log 2+|A|)*(1+|r|)*(1+|A-r-2*log (cosh u)|) := by
  have hl2 : 0≤log 2 := log_nonneg (by norm_num)
  have hlc : 0≤log (cosh u) := log_nonneg (one_le_cosh u)
  have hab := abs_le_log_cosh u
  have hs := neg_le_abs (A-r-2*log (cosh u))
  have hA := le_abs_self A
  have hr := neg_le_abs r
  have hb : 1+|u|≤1+2*log 2+|A|+|r|+|A-r-2*log (cosh u)| := by linarith
  apply hb.trans
  have har := abs_nonneg r
  have has := abs_nonneg (A-r-2*log (cosh u))
  nlinarith [mul_nonneg har has,mul_nonneg (show 0≤2*log 2+|A| by positivity)
    (show 0≤|r|+|A-r-2*log (cosh u)|+|r| *|A-r-2*log (cosh u)| by positivity)]

lemma product_decay {a b c L f g CF CG : ℝ} (ha : 0<a) (_hb : 0<b) (hc : 0<c)
    (hf : 0≤f) (hg : 0≤g) (hCF : 0≤CF) (_hCG : 0≤CG)
    (hctrl : c≤L*a*b) (hF : a^4*f≤CF) (hG : b^2*g≤CG) :
    f*g≤CF*CG*L^2/(a^2*c^2) := by
  have hsq := pow_le_pow_left₀ hc.le hctrl 2
  have hfg := mul_le_mul hF hG (mul_nonneg (sq_nonneg b) hg) hCF
  have h1 := mul_le_mul_of_nonneg_left hsq (show 0≤a^2*f*g by positivity)
  have h2 := mul_le_mul_of_nonneg_left hfg (sq_nonneg L)
  apply (le_div_iff₀ (mul_pos (sq_pos_of_pos ha) (sq_pos_of_pos hc))).mpr
  nlinarith only [h1,h2]

/-- A fixed integrable reciprocal-square envelope on the real line. -/
def weight (x : ℝ) : ℝ := 1/(1+|x|)^2

lemma weight_nonneg (x : ℝ) : 0≤weight x := by unfold weight; positivity

lemma integrable_weight : Integrable weight := by
  have h := integrable_one_add_norm (E:=ℝ) (μ:=volume) (by norm_num : (Module.finrank ℝ ℝ:ℝ)<2)
  convert h using 1
  ext x
  simp [weight]

/-- Polynomial logarithmic envelopes imply an integrable product majorant. -/
theorem bound (F G : ℝ→ℂ) (CF CG A r u : ℝ) (hCF : 0≤CF) (hCG : 0≤CG)
    (hF : ∀x,(1+|x|)^4*‖F x‖≤CF) (hG : ∀x,(1+|x|)^2*‖G x‖≤CG) :
    ‖F r‖*‖G (A-r-2*log (cosh u))‖≤
      (CF*CG*(1+2*log 2+|A|)^2)*weight r*weight u := by
  have h := product_decay (by positivity) (by positivity) (by positivity)
    (norm_nonneg (F r)) (norm_nonneg (G (A-r-2*log (cosh u)))) hCF hCG
    (height_control A r u) (hF r) (hG (A-r-2*log (cosh u)))
  apply h.trans_eq
  simp only [weight,mul_inv_rev,div_eq_mul_inv,one_mul]
  ring

lemma integrable_product_weight (C : ℝ) :
    Integrable (fun p : ℝ×ℝ => C*weight p.1*weight p.2) (volume.prod volume) := by
  simpa only [mul_assoc] using (integrable_weight.mul_prod integrable_weight).const_mul C

end DirichletWeylBound.LogCoshPolynomialBound
