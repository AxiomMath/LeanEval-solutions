module

public import LeanEval.DirichletWeyl.WeylBoundDraft.VerticalContour
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.VerticalResidue

open Complex MeasureTheory Filter Set VerticalContour
open scoped Topology

/-- The paired inverse kernel is integrable, although either vertical inverse is not. -/
theorem inverse_pair_eq (c t : ℝ) :
    ((c : ℂ) + (t : ℂ) * I)⁻¹ - ((-c : ℂ) + (t : ℂ) * I)⁻¹ =
      ((2 * c / (c ^ 2 + t ^ 2) : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [Complex.sub_re, Complex.ofReal_re]
    simp [Complex.inv_re, Complex.normSq_apply, pow_two]
    ring
  · rw [Complex.sub_im, Complex.ofReal_im]
    simp [Complex.inv_im, Complex.normSq_apply]

theorem inverse_pair_scaled {c : ℝ} (hc : 0 < c) (t : ℝ) :
    ((c : ℂ) + (t : ℂ) * I)⁻¹ - ((-c : ℂ) + (t : ℂ) * I)⁻¹ =
      (((2 / c) * (1 + ((1 / c) * t) ^ 2)⁻¹ : ℝ) : ℂ) := by
  rw [inverse_pair_eq]
  congr 1
  have hd : c ^ 2 + t ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have he : 1 + ((1 / c) * t) ^ 2 ≠ 0 := ne_of_gt (by positivity)
  field_simp

theorem integrable_inverse_pair {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ =>
      ((c : ℂ) + (t : ℂ) * I)⁻¹ - ((-c : ℂ) + (t : ℂ) * I)⁻¹) := by
  simp_rw [inverse_pair_scaled hc]
  exact ((integrable_inv_one_add_mul_sq (one_div_ne_zero hc.ne')).const_mul (2 / c)).ofReal

theorem integral_inverse_pair {c : ℝ} (hc : 0 < c) :
    (∫ t : ℝ, ((c : ℂ) + (t : ℂ) * I)⁻¹ - ((-c : ℂ) + (t : ℂ) * I)⁻¹) =
      (2 * Real.pi : ℂ) := by
  simp_rw [inverse_pair_scaled hc]
  rw [integral_complex_ofReal, integral_const_mul, integral_univ_inv_one_add_mul_sq]
  rw [abs_of_pos (one_div_pos.mpr hc)]
  push_cast
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  field_simp [hcC]

/-- A rectangle argument needs integrability of the paired difference, not each side. -/
theorem integral_vertical_difference_eq_zero (G : ℂ → ℂ) (a b : ℝ)
    (hG : Differentiable ℂ G)
    (hpair : Integrable (fun t : ℝ =>
      G ((b : ℂ) + (t : ℂ) * I) - G ((a : ℂ) + (t : ℂ) * I)))
    (htop : Tendsto (horizontalIntegral G a b) atTop (𝓝 0))
    (hbot : Tendsto (horizontalIntegral G a b) atBot (𝓝 0)) :
    (∫ t : ℝ, G ((b : ℂ) + (t : ℂ) * I) - G ((a : ℂ) + (t : ℂ) * I)) = 0 := by
  have hrect (T : ℝ) :
      horizontalIntegral G a b (-T) - horizontalIntegral G a b T +
        I * (∫ t in -T..T, G ((b : ℂ) + (t : ℂ) * I) -
          G ((a : ℂ) + (t : ℂ) * I)) = 0 := by
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G
      ((a : ℂ) + (-T : ℝ) * I) ((b : ℂ) + (T : ℂ) * I) hG.differentiableOn
    have hia : IntervalIntegrable (fun t : ℝ => G ((a : ℂ) + (t : ℂ) * I)) volume (-T) T :=
      (hG.continuous.comp (show Continuous (fun t : ℝ => (a : ℂ) + (t : ℂ) * I) by fun_prop)).intervalIntegrable _ _
    have hib : IntervalIntegrable (fun t : ℝ => G ((b : ℂ) + (t : ℂ) * I)) volume (-T) T :=
      (hG.continuous.comp (show Continuous (fun t : ℝ => (b : ℂ) + (t : ℂ) * I) by fun_prop)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hib hia]
    simpa [horizontalIntegral, smul_eq_mul, mul_sub, sub_eq_add_neg, add_assoc, mul_add, mul_neg] using h
  have hp := intervalIntegral_tendsto_integral hpair tendsto_neg_atTop_atBot tendsto_id
  have hlim := ((hbot.comp tendsto_neg_atTop_atBot).sub htop).add
    ((tendsto_const_nhds (x := I)).mul hp)
  have hz : (0 : ℂ) = I * (∫ t : ℝ, G ((b : ℂ) + (t : ℂ) * I) -
      G ((a : ℂ) + (t : ℂ) * I)) := by
    simpa only [sub_self, zero_add] using
      (tendsto_nhds_unique (by simpa only [Function.comp_apply, id_eq, hrect] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℂ)) atTop (𝓝 0))) hlim)
  exact (mul_eq_zero.mp hz.symm).resolve_left I_ne_zero

/-- An inverse kernel decays uniformly along bounded horizontal segments. -/
theorem norm_horizontal_inverse_le (a b t : ℝ) (ht : t ≠ 0) :
    ‖horizontalIntegral (fun z : ℂ => z⁻¹) a b t‖ ≤ (1 / |t|) * |b - a| := by
  apply norm_horizontalIntegral_le
  intro x hx
  have habs : |t| ≤ ‖(x : ℂ) + (t : ℂ) * I‖ := by
    simpa using Complex.abs_im_le_norm ((x : ℂ) + (t : ℂ) * I)
  simpa only [norm_inv, one_div] using one_div_le_one_div_of_le (abs_pos.mpr ht) habs

theorem horizontal_inverse_tendsto_zero (a b : ℝ) {l : Filter ℝ}
    (habs : Tendsto (fun t : ℝ => |t|) l atTop) :
    Tendsto (horizontalIntegral (fun z : ℂ => z⁻¹) a b) l (𝓝 0) := by
  apply squeeze_zero_norm'
  · filter_upwards [habs.eventually_ne_atTop 0] with t ht
    exact norm_horizontal_inverse_le a b t (fun he => ht (by simp [he]))
  · simpa only [one_div, zero_mul, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp habs).mul_const |b - a|

theorem dslope_zero_eq (F : ℂ → ℂ) {z : ℂ} (hz : z ≠ 0) :
    dslope F 0 z = F z / z - F 0 * z⁻¹ := by
  rw [dslope_of_ne F hz, slope_def_field]
  simp only [sub_zero, div_eq_mul_inv, sub_mul]

theorem horizontal_dslope_eq (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (a b t : ℝ) (ht : t ≠ 0) :
    horizontalIntegral (dslope F 0) a b t =
      horizontalIntegral (fun z => F z / z) a b t -
        F 0 * horizontalIntegral (fun z : ℂ => z⁻¹) a b t := by
  have hn (x : ℝ) : (x : ℂ) + (t : ℂ) * I ≠ 0 := by
    intro he
    have hh := congrArg Complex.im he
    simp at hh
    exact ht hh
  have hl : Continuous (fun x : ℝ => (x : ℂ) + (t : ℂ) * I) := by fun_prop
  have hi := hl.inv₀ hn
  have hq := (hF.continuous.comp hl).div hl hn
  unfold horizontalIntegral
  simp_rw [dslope_zero_eq F (hn _)]
  have hqi : IntervalIntegrable (fun x : ℝ => F ((x : ℂ) + (t : ℂ) * I) /
      ((x : ℂ) + (t : ℂ) * I)) volume a b := hq.intervalIntegrable _ _
  have hii : IntervalIntegrable (fun x : ℝ => F 0 * ((x : ℂ) + (t : ℂ) * I)⁻¹) volume a b :=
    (continuous_const.mul hi).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hqi hii, intervalIntegral.integral_const_mul]

theorem horizontal_dslope_tendsto_zero (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (a b : ℝ) {l : Filter ℝ} (habs : Tendsto (fun t : ℝ => |t|) l atTop)
    (hlim : Tendsto (horizontalIntegral (fun z => F z / z) a b) l (𝓝 0)) :
    Tendsto (horizontalIntegral (dslope F 0) a b) l (𝓝 0) := by
  have hi := horizontal_inverse_tendsto_zero a b habs
  have h := hlim.sub ((tendsto_const_nhds (x := F 0)).mul hi)
  have he : ∀ᶠ t in l, horizontalIntegral (dslope F 0) a b t =
      horizontalIntegral (fun z => F z / z) a b t -
        F 0 * horizontalIntegral (fun z : ℂ => z⁻¹) a b t := by
    filter_upwards [habs.eventually_ne_atTop 0] with t ht
    exact horizontal_dslope_eq F hF a b t (fun he => ht (by simp [he]))
  have h' : Tendsto (fun t => horizontalIntegral (fun z => F z / z) a b t -
      F 0 * horizontalIntegral (fun z : ℂ => z⁻¹) a b t) l (𝓝 0) := by
    simpa only [mul_zero, sub_zero] using h
  exact h'.congr' (he.mono fun t ht => ht.symm)

/-- The simple-pole contour shift, normalized with dt on each vertical line. -/
theorem vertical_residue_formula (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (c : ℝ) (hc : 0 < c)
    (hplus : Integrable (fun t : ℝ => F ((c : ℂ) + (t : ℂ) * I) /
      ((c : ℂ) + (t : ℂ) * I)))
    (hminus : Integrable (fun t : ℝ => F ((-c : ℂ) + (t : ℂ) * I) /
      ((-c : ℂ) + (t : ℂ) * I)))
    (htop : Tendsto (horizontalIntegral (fun z => F z / z) (-c) c) atTop (𝓝 0))
    (hbot : Tendsto (horizontalIntegral (fun z => F z / z) (-c) c) atBot (𝓝 0)) :
    verticalIntegral (fun z => F z / z) c - verticalIntegral (fun z => F z / z) (-c) =
      (2 * Real.pi : ℂ) * F 0 := by
  have hG : Differentiable ℂ (dslope F 0) :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope
      (f := F) (c := 0) (s := Set.univ) Filter.univ_mem).mpr hF.differentiableOn)
  have hn (a t : ℝ) (ha : a ≠ 0) : (a : ℂ) + (t : ℂ) * I ≠ 0 := by
    intro he
    have hh := congrArg Complex.re he
    simp at hh
    exact ha hh
  have hdecomp (t : ℝ) :
      dslope F 0 ((c : ℂ) + (t : ℂ) * I) - dslope F 0 ((-c : ℂ) + (t : ℂ) * I) =
        (F ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I) -
          F ((-c : ℂ) + (t : ℂ) * I) / ((-c : ℂ) + (t : ℂ) * I)) -
        F 0 * (((c : ℂ) + (t : ℂ) * I)⁻¹ - ((-c : ℂ) + (t : ℂ) * I)⁻¹) := by
    rw [dslope_zero_eq F (hn c t hc.ne'),
      dslope_zero_eq F (by simpa using hn (-c) t (neg_ne_zero.mpr hc.ne'))]
    ring
  have hint := (hplus.sub hminus).sub ((integrable_inverse_pair hc).const_mul (F 0))
  have hpair : Integrable (fun t : ℝ => dslope F 0 ((c : ℂ) + (t : ℂ) * I) -
      dslope F 0 (((-c : ℝ) : ℂ) + (t : ℂ) * I)) := by
    simpa only [Complex.ofReal_neg] using
      hint.congr (Filter.Eventually.of_forall (fun t => (hdecomp t).symm))
  have hz := integral_vertical_difference_eq_zero (dslope F 0) (-c) c hG hpair
    (horizontal_dslope_tendsto_zero F hF (-c) c tendsto_abs_atTop_atTop htop)
    (horizontal_dslope_tendsto_zero F hF (-c) c tendsto_abs_atBot_atTop hbot)
  simp only [Complex.ofReal_neg] at hz
  simp_rw [hdecomp] at hz
  have hdiff : Integrable (fun t : ℝ =>
      F ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I) -
      F ((-c : ℂ) + (t : ℂ) * I) / ((-c : ℂ) + (t : ℂ) * I)) := hplus.sub hminus
  rw [integral_sub hdiff ((integrable_inverse_pair hc).const_mul (F 0)),
    integral_sub hplus hminus, integral_const_mul, integral_inverse_pair hc] at hz
  unfold verticalIntegral
  simp only [Complex.ofReal_neg]
  linear_combination hz

end DirichletWeylBound.VerticalResidue
