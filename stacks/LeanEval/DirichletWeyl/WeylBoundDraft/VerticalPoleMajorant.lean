module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GL2AFEWeightResidue
public import LeanEval.DirichletWeyl.WeylBoundDraft.MellinContourShift

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.VerticalPoleMajorant

open Complex Real MeasureTheory Filter Set VerticalContour
open scoped Topology

/-- Absolute integrability away from the pole follows from the actual strip majorant. -/
theorem integrable_div_line (F : ℂ → ℂ) (a b x C : ℝ)
    (hF : DifferentiableOn ℂ F {z | z.re ∈ uIcc a b})
    (hx : x ∈ uIcc a b) (hx0 : x ≠ 0) (hC : 0 ≤ C)
    (hb : ∀ t : ℝ, ‖F ((x : ℂ)+(t : ℂ)*I)‖ ≤ C/(1+|t|)^2) :
    Integrable (fun t : ℝ => F ((x : ℂ)+(t : ℂ)*I)/((x : ℂ)+(t : ℂ)*I)) := by
  have hn (t : ℝ) : (x : ℂ)+(t : ℂ)*I ≠ 0 := by
    intro hz
    have := congrArg Complex.re hz
    exact hx0 (by simpa using this)
  have hline : Continuous (fun t : ℝ => (x : ℂ)+(t : ℂ)*I) := by fun_prop
  have hc : Continuous (fun t : ℝ => F ((x : ℂ)+(t : ℂ)*I)) := by
    apply hF.continuousOn.comp_continuous hline
    intro t
    simpa using hx
  apply (MellinContourShift.inverse_square_majorant (C/|x|)).1.mono'
    (hc.div hline hn).aestronglyMeasurable
  filter_upwards [] with t
  have hnorm : |x| ≤ ‖(x : ℂ)+(t : ℂ)*I‖ := by
    simpa using Complex.abs_re_le_norm ((x : ℂ)+(t : ℂ)*I)
  simp only [Pi.div_apply,norm_div]
  calc
    _ ≤ (C/(1+|t|)^2)/‖(x : ℂ)+(t : ℂ)*I‖ :=
      div_le_div_of_nonneg_right (hb t) (norm_nonneg _)
    _ ≤ (C/(1+|t|)^2)/|x| :=
      div_le_div_of_nonneg_left (by positivity) (abs_pos.mpr hx0) hnorm
    _ = (C/|x|)/(1+|t|)^2 := by ring

/-- Uniform decay of the filled numerator removes every horizontal-edge condition. -/
theorem horizontal_div_tendsto (F : ℂ → ℂ) (a b C : ℝ)
    (hb : ∀ x ∈ uIcc a b, ∀ t : ℝ, ‖F ((x : ℂ)+(t : ℂ)*I)‖ ≤ C/(1+|t|)^2)
    {l : Filter ℝ} (hl : Tendsto (fun t : ℝ => |t|) l atTop) :
    Tendsto (horizontalIntegral (fun z => F z/z) a b) l (𝓝 0) := by
  have hlim : Tendsto (fun t : ℝ => C/(1+|t|)^2*|b-a|) l (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop hl)
    simpa only [Function.comp_def,div_eq_mul_inv,inv_pow,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul] using
      ((h.pow 2).const_mul C).mul_const |b-a|
  apply squeeze_zero_norm' _ hlim
  filter_upwards [hl.eventually_ge_atTop 1] with t ht
  apply norm_horizontalIntegral_le
  intro x hx
  have hd : 1 ≤ ‖(x : ℂ)+(t : ℂ)*I‖ :=
    ht.trans (by simpa using Complex.abs_im_le_norm ((x : ℂ)+(t : ℂ)*I))
  rw [norm_div]
  calc
    _ ≤ ‖F ((x : ℂ)+(t : ℂ)*I)‖ := div_le_self (norm_nonneg _) hd
    _ ≤ _ := hb x hx t

/-- Simple-pole residue formula with genuine integrability and horizontal limits derived
from one inverse-square bound on the holomorphic numerator. -/
theorem residue_formula (F : ℂ → ℂ) (c : ℝ) (hc : 0 < c)
    (hF : DifferentiableOn ℂ F {z | z.re ∈ uIcc (-c) c})
    (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ x ∈ uIcc (-c) c, ∀ t : ℝ, ‖F ((x : ℂ)+(t : ℂ)*I)‖ ≤ C/(1+|t|)^2) :
    verticalIntegral (fun z => F z/z) c - verticalIntegral (fun z => F z/z) (-c) =
      (2*π : ℂ)*F 0 := by
  exact GL2AFEWeightResidue.vertical_residue_formula_on F c hc hF
    (integrable_div_line F (-c) c c C hF right_mem_uIcc hc.ne' hC (hb c right_mem_uIcc))
    (by simpa only [Complex.ofReal_neg] using
      integrable_div_line F (-c) c (-c) C hF left_mem_uIcc (neg_ne_zero.mpr hc.ne') hC (hb (-c) left_mem_uIcc))
    (horizontal_div_tendsto F (-c) c C hb tendsto_abs_atTop_atTop)
    (horizontal_div_tendsto F (-c) c C hb tendsto_abs_atBot_atTop)

end DirichletWeylBound.VerticalPoleMajorant
