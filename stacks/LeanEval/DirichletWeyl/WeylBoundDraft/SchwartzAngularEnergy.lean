module
public import LeanEval.DirichletWeyl.WeylBoundDraft.SchwartzCompactCutoff
import LeanEval.DirichletWeyl.WeylBoundDraft.L2MassControl

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.SchwartzAngularEnergy
open Complex MeasureTheory SchwartzCompactCutoff
open scoped FourierTransform

/-- Angular Fourier transform of a genuine Schwartz logarithmic seed. -/
def transform (g : SchwartzMap ℝ ℂ) (t : ℝ) : ℂ := (𝓕 g) (t/(2*Real.pi))

lemma transform_D (g : SchwartzMap ℝ ℂ) (t : ℝ) :
    transform (FourierLogLaplacian.D g) t=I*(t:ℂ)*transform g t := by
  rw [transform,FourierLogLaplacian.fourier_D]
  change (2*(Real.pi:ℂ)*I)*((t/(2*Real.pi):ℝ):ℂ)*(𝓕 g) (t/(2*Real.pi))=_
  push_cast
  unfold transform
  field_simp

lemma transform_jet (k : ℕ) (g : SchwartzMap ℝ ℂ) (t : ℝ) :
    transform (jet k g) t=(I*(t:ℂ))^k*transform g t := by
  induction k with
  | zero => simp only [jet,pow_zero,one_mul]
  | succ k ih => rw [jet,transform_D,ih,pow_succ]; ring

lemma norm_transform_jet (k : ℕ) (g : SchwartzMap ℝ ℂ) (t : ℝ) :
    ‖transform (jet k g) t‖=|t|^k*‖transform g t‖ := by
  rw [transform_jet,norm_mul,norm_pow,norm_mul,norm_I,Complex.norm_real,Real.norm_eq_abs,one_mul]

lemma integrable_norm_sq (g : SchwartzMap ℝ ℂ) : Integrable (fun t=>‖transform g t‖^2) := by
  have hi := (memLp_two_iff_integrable_sq_norm ((𝓕 g).memLp 2 volume).aestronglyMeasurable).mp
    ((𝓕 g).memLp 2 volume)
  simpa only [transform,div_eq_mul_inv] using hi.comp_mul_right' (inv_ne_zero (by positivity : (2*Real.pi:ℝ)≠0))

lemma integral_norm_sq (g : SchwartzMap ℝ ℂ) :
    (∫ t,‖transform g t‖^2)=(2*Real.pi)*‖g.toLp 2 volume‖^2 := by
  change (∫ t,‖(𝓕 g) (t/(2*Real.pi))‖^2)=_
  have he : (∫ t,‖(𝓕 g) (t/(2*Real.pi))‖^2)=
      |2*Real.pi| • ∫ t,‖(𝓕 g) t‖^2 :=
    Measure.integral_comp_div (fun t=>‖(𝓕 g) t‖^2) (2*Real.pi)
  apply he.trans
  rw [abs_of_pos (by positivity : (0:ℝ)<2*Real.pi),smul_eq_mul,SchwartzMap.integral_norm_sq_fourier]
  congr 1
  rw [←L2MassControl.integral_sq_norm]
  apply integral_congr_ae
  filter_upwards [g.coeFn_toLp 2 volume] with t ht
  rw [ht]

lemma weighted_pointwise (g : SchwartzMap ℝ ℂ) (t : ℝ) :
    (1+|t|)^16*‖transform g t‖^2≤
      2^16*(‖transform g t‖^2+‖transform (jet 8 g) t‖^2) := by
  rw [norm_transform_jet,mul_pow,←pow_mul]
  have hh : (1+|t|)^16≤(2:ℝ)^16*(1+|t|^16) := by
    by_cases ht : |t|≤1
    · calc
        _ ≤ (2:ℝ)^16 := pow_le_pow_left₀ (by positivity) (by linarith) 16
        _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg (abs_nonneg t) 16])
    · have ht : 1≤|t| := (lt_of_not_ge ht).le
      calc
        _ ≤ (2*|t|)^16 := pow_le_pow_left₀ (by positivity) (by linarith) 16
        _ = (2:ℝ)^16*|t|^16 := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have H := mul_le_mul_of_nonneg_right hh (sq_nonneg ‖transform g t‖)
  norm_num only [Nat.reduceMul]
  exact H.trans_eq (by ring)

/-- The polynomial weight sufficient for the actual matrix's fifteenth-order growth. -/
def energy (g : SchwartzMap ℝ ℂ) : ℝ := ∫ t,(1+|t|)^16*‖transform g t‖^2

lemma integrable_weighted (g : SchwartzMap ℝ ℂ) :
    Integrable (fun t : ℝ=>(1+|t|)^16*‖transform g t‖^2) := by
  have hi := ((integrable_norm_sq g).add (integrable_norm_sq (jet 8 g))).const_mul ((2:ℝ)^16)
  apply hi.mono' (by unfold transform; fun_prop)
  exact Filter.Eventually.of_forall (fun t=>by
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact weighted_pointwise g t)

lemma energy_le (g : SchwartzMap ℝ ℂ) :
    energy g≤2^16*(2*Real.pi)*(‖g.toLp 2 volume‖^2+‖(jet 8 g).toLp 2 volume‖^2) := by
  have hi := ((integrable_norm_sq g).add (integrable_norm_sq (jet 8 g))).const_mul ((2:ℝ)^16)
  have H := integral_mono (integrable_weighted g) hi (weighted_pointwise g)
  simp only [Pi.add_apply] at H
  rw [integral_const_mul,integral_add (integrable_norm_sq g) (integrable_norm_sq (jet 8 g)),
    integral_norm_sq,integral_norm_sq] at H
  exact H.trans_eq (by ring)

lemma energy_nonneg (g : SchwartzMap ℝ ℂ) : 0≤energy g := integral_nonneg (fun _=>by positivity)

end DirichletWeylBound.SchwartzAngularEnergy
