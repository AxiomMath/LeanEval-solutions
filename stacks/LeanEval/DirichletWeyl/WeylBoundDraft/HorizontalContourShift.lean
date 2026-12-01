module
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.HorizontalContourShift
open Complex MeasureTheory Filter Set
open scoped Topology

def line (F : ℂ→ℂ) (a : ℝ) : ℂ := ∫ t : ℝ,F ((t:ℂ)+(a:ℂ)*I)
def edge (F : ℂ→ℂ) (a b t : ℝ) : ℂ := ∫ y in a..b,F ((t:ℂ)+(y:ℂ)*I)

theorem line_eq (F : ℂ→ℂ) (a b : ℝ)
    (hF : DifferentiableOn ℂ F {z | z.im ∈ uIcc a b})
    (ha : Integrable (fun t : ℝ => F ((t:ℂ)+(a:ℂ)*I)))
    (hb : Integrable (fun t : ℝ => F ((t:ℂ)+(b:ℂ)*I)))
    (htop : Tendsto (edge F a b) atTop (𝓝 0))
    (hbot : Tendsto (edge F a b) atBot (𝓝 0)) : line F a=line F b := by
  have hrect (T : ℝ) :
      (∫ t in -T..T,F ((t:ℂ)+(a:ℂ)*I))-(∫ t in -T..T,F ((t:ℂ)+(b:ℂ)*I))+
        I*edge F a b T-I*edge F a b (-T)=0 := by
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
      ((-T:ℝ)+(a:ℂ)*I) ((T:ℂ)+(b:ℂ)*I) (hF.mono ?_)
    · simpa [edge,smul_eq_mul] using h
    · intro z hz
      simpa using hz.2
  have hla := intervalIntegral_tendsto_integral ha tendsto_neg_atTop_atBot tendsto_id
  have hlb := intervalIntegral_tendsto_integral hb tendsto_neg_atTop_atBot tendsto_id
  have hlim := ((hla.sub hlb).add (htop.const_mul I)).sub
    ((hbot.comp tendsto_neg_atTop_atBot).const_mul I)
  have hz : (0:ℂ)=line F a-line F b := by
    simpa only [mul_zero,add_zero,sub_zero,line] using
      (tendsto_nhds_unique (by simpa only [Function.comp_apply,id_eq,hrect] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0:ℂ)) atTop (𝓝 0))) hlim)
  exact sub_eq_zero.mp hz.symm

theorem line_eq_of_majorant (F : ℂ→ℂ) (a b : ℝ)
    (hF : DifferentiableOn ℂ F {z | z.im ∈ uIcc a b})
    (g : ℝ→ℝ) (hg : Integrable g)
    (hb : ∀ y∈uIcc a b,∀t : ℝ,‖F ((t:ℂ)+(y:ℂ)*I)‖≤g t)
    (ht : Tendsto g atTop (𝓝 0)) (hbot : Tendsto g atBot (𝓝 0)) : line F a=line F b := by
  have hc (y : ℝ) (hy : y∈uIcc a b) : Continuous (fun t : ℝ => F ((t:ℂ)+(y:ℂ)*I)) := by
    apply hF.continuousOn.comp_continuous (by fun_prop)
    intro t
    simpa using hy
  have hi (y : ℝ) (hy : y∈uIcc a b) : Integrable (fun t : ℝ => F ((t:ℂ)+(y:ℂ)*I)) :=
    hg.mono' (hc y hy).aestronglyMeasurable (Eventually.of_forall (hb y hy))
  have he (t : ℝ) : ‖edge F a b t‖≤g t*|b-a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun y hy => hb y (uIoc_subset_uIcc hy) t)
  apply line_eq F a b hF (hi a left_mem_uIcc) (hi b right_mem_uIcc)
  · apply squeeze_zero_norm he
    simpa using ht.mul_const |b-a|
  · apply squeeze_zero_norm he
    simpa using hbot.mul_const |b-a|

lemma inverse_square (C : ℝ) :
    Integrable (fun t : ℝ => C/(1+|t|)^2) ∧
      Tendsto (fun t : ℝ => C/(1+|t|)^2) atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ => C/(1+|t|)^2) atBot (𝓝 0) := by
  have hi : Integrable (fun t : ℝ => (1+‖t‖)^(-((2:ℕ):ℝ))) :=
    integrable_one_add_norm (by norm_num : (Module.finrank ℝ ℝ:ℝ)<2)
  refine ⟨?_,?_,?_⟩
  · simpa only [Real.norm_eq_abs,Real.rpow_neg_natCast,zpow_neg,zpow_natCast,div_eq_mul_inv] using hi.const_mul C
  · have h := tendsto_inv_atTop_zero.comp ((tendsto_const_nhds (x:=(1:ℝ))).add_atTop tendsto_abs_atTop_atTop)
    simpa only [Function.comp_def,div_eq_mul_inv,inv_pow,zero_pow (by decide : 2≠0),mul_zero] using (h.pow 2).const_mul C
  · have h := tendsto_inv_atTop_zero.comp ((tendsto_const_nhds (x:=(1:ℝ))).add_atTop tendsto_abs_atBot_atTop)
    simpa only [Function.comp_def,div_eq_mul_inv,inv_pow,zero_pow (by decide : 2≠0),mul_zero] using (h.pow 2).const_mul C

end DirichletWeylBound.HorizontalContourShift
