module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.LinearCombination

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.VerticalContour

open Complex MeasureTheory Filter Set
open scoped Topology

noncomputable def verticalIntegral (F : ℂ → ℂ) (a : ℝ) : ℂ :=
  ∫ t : ℝ, F ((a : ℂ) + (t : ℂ) * I)

noncomputable def horizontalIntegral (F : ℂ → ℂ) (a b t : ℝ) : ℂ :=
  ∫ x in a..b, F ((x : ℂ) + (t : ℂ) * I)

/-- Cauchy's theorem on expanding rectangles, with all improper-integral hypotheses explicit. -/
theorem vertical_integral_eq_of_horizontal_limits (F : ℂ → ℂ) (a b : ℝ)
    (hF : DifferentiableOn ℂ F {z | z.re ∈ Set.uIcc a b})
    (ha : Integrable (fun t : ℝ => F ((a : ℂ) + (t : ℂ) * I)))
    (hb : Integrable (fun t : ℝ => F ((b : ℂ) + (t : ℂ) * I)))
    (htop : Tendsto (horizontalIntegral F a b) atTop (𝓝 0))
    (hbot : Tendsto (horizontalIntegral F a b) atBot (𝓝 0)) :
    verticalIntegral F a = verticalIntegral F b := by
  have hrect (T : ℝ) :
      horizontalIntegral F a b (-T) - horizontalIntegral F a b T +
        I * (∫ t in -T..T, F ((b : ℂ) + (t : ℂ) * I)) -
        I * (∫ t in -T..T, F ((a : ℂ) + (t : ℂ) * I)) = 0 := by
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
      ((a : ℂ) + (-T : ℝ) * I) ((b : ℂ) + (T : ℂ) * I) (hF.mono ?_)
    · simpa [horizontalIntegral, smul_eq_mul] using h
    · intro z hz
      simpa using hz.1
  have hla := intervalIntegral_tendsto_integral ha tendsto_neg_atTop_atBot tendsto_id
  have hlb := intervalIntegral_tendsto_integral hb tendsto_neg_atTop_atBot tendsto_id
  have hlim := (((hbot.comp tendsto_neg_atTop_atBot).sub htop).add
    ((tendsto_const_nhds (x := I)).mul hlb)).sub ((tendsto_const_nhds (x := I)).mul hla)
  have hz : (0 : ℂ) = I * verticalIntegral F b - I * verticalIntegral F a := by
    simpa only [zero_sub, sub_zero, zero_add, verticalIntegral] using
      (tendsto_nhds_unique (by simpa only [Function.comp_apply, id_eq, hrect] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℂ)) atTop (𝓝 0))) hlim)
  apply mul_left_cancel₀ I_ne_zero
  linear_combination hz

theorem norm_horizontalIntegral_le (F : ℂ → ℂ) (a b t : ℝ) (g : ℝ → ℝ)
    (hbound : ∀ x ∈ Set.uIcc a b, ‖F ((x : ℂ) + (t : ℂ) * I)‖ ≤ g t) :
    ‖horizontalIntegral F a b t‖ ≤ g t * |b - a| := by
  exact intervalIntegral.norm_integral_le_of_norm_le_const
    (fun x hx => hbound x (Set.uIoc_subset_uIcc hx))

/-- An integrable strip majorant tending to zero supplies every contour-shift hypothesis. -/
theorem vertical_integral_eq_of_majorant (F : ℂ → ℂ) (a b : ℝ)
    (hF : DifferentiableOn ℂ F {z | z.re ∈ Set.uIcc a b})
    (g : ℝ → ℝ) (hg : Integrable g)
    (hbound : ∀ x ∈ Set.uIcc a b, ∀ t : ℝ, ‖F ((x : ℂ) + (t : ℂ) * I)‖ ≤ g t)
    (hgtop : Tendsto g atTop (𝓝 0)) (hgbot : Tendsto g atBot (𝓝 0)) :
    verticalIntegral F a = verticalIntegral F b := by
  have hcont (x : ℝ) (hx : x ∈ Set.uIcc a b) :
      Continuous (fun t : ℝ => F ((x : ℂ) + (t : ℂ) * I)) := by
    apply hF.continuousOn.comp_continuous (by fun_prop)
    intro t
    simpa using hx
  have hint (x : ℝ) (hx : x ∈ Set.uIcc a b) :
      Integrable (fun t : ℝ => F ((x : ℂ) + (t : ℂ) * I)) :=
    hg.mono' (hcont x hx).aestronglyMeasurable (Filter.Eventually.of_forall (hbound x hx))
  apply vertical_integral_eq_of_horizontal_limits F a b hF
    (hint a (Set.left_mem_uIcc)) (hint b (Set.right_mem_uIcc))
  · apply squeeze_zero_norm (fun t => norm_horizontalIntegral_le F a b t g (fun x hx => hbound x hx t))
    simpa using hgtop.mul_const |b - a|
  · apply squeeze_zero_norm (fun t => norm_horizontalIntegral_le F a b t g (fun x hx => hbound x hx t))
    simpa using hgbot.mul_const |b - a|

end DirichletWeylBound.VerticalContour
