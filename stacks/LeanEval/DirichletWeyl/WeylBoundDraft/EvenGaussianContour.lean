module

public import LeanEval.DirichletWeyl.WeylBoundDraft.VerticalResidue
public import LeanEval.DirichletWeyl.WeylBoundDraft.GaussianVerticalGrowth

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set
open scoped Topology

namespace DirichletWeylBound.EvenGaussianContour

/-- A quantitative strip bound with a genuine Gaussian in the vertical variable. -/
def GaussianStripBound (F : ℂ → ℂ) (j : ℕ) : Prop :=
  ∀ c : ℝ, 0 ≤ c → ∃ K L : ℝ, 0 < K ∧ ∀ z : ℂ, |z.re| ≤ c →
    ‖F z‖ ≤ K*GaussianMellinComplement.envelope j 0 L z.im

/-- Every noncentral vertical quotient integral is absolutely convergent. -/
theorem integrable_kernel_div_vertical (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (j : ℕ) (hj : 1 ≤ j) (hbound : GaussianStripBound F j) (x : ℝ) (hx : x ≠ 0) :
    Integrable (fun v : ℝ => F ((x : ℂ) + (v : ℂ) * I) /
      ((x : ℂ) + (v : ℂ) * I)) := by
  obtain ⟨K,L,hK,hb⟩ := hbound |x| (abs_nonneg x)
  have hxpos : 0 < |x| := abs_pos.mpr hx
  have hnz (v : ℝ) : (x : ℂ) + (v : ℂ) * I ≠ 0 := by
    intro h
    apply hx
    simpa using congrArg Complex.re h
  have hcont : Continuous (fun v : ℝ => F ((x : ℂ) + (v : ℂ) * I) /
      ((x : ℂ) + (v : ℂ) * I)) :=
    ((hF.continuous.comp (by fun_prop)).div (by fun_prop) hnz)
  apply ((GaussianMellinComplement.integrable_envelope j 0 L hj).const_mul (K / |x|)).mono'
    hcont.aestronglyMeasurable
  exact Eventually.of_forall fun v => by
    have h := hb ((x : ℂ) + (v : ℂ) * I) (by simp)
    have hz : |x| ≤ ‖(x : ℂ) + (v : ℂ) * I‖ := by
      simpa using Complex.abs_re_le_norm ((x : ℂ) + (v : ℂ) * I)
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, mul_one, mul_zero,
      add_zero, zero_add] at h
    rw [norm_div]
    calc
      _ ≤ (K * GaussianMellinComplement.envelope j 0 L v) / ‖(x : ℂ) + (v : ℂ) * I‖ :=
        div_le_div_of_nonneg_right h (norm_nonneg _)
      _ ≤ (K * GaussianMellinComplement.envelope j 0 L v) / |x| :=
        div_le_div_of_nonneg_left
          (mul_nonneg hK.le (GaussianMellinComplement.envelope_nonneg _ _ _ _)) hxpos hz
      _ = _ := by ring

/-- The horizontal edges tend to zero at both ends of the strip. -/
theorem kernel_horizontal_tendsto (F : ℂ → ℂ) (_hF : Differentiable ℂ F)
    (j : ℕ) (hj : 1 ≤ j) (hbound : GaussianStripBound F j) (c : ℝ) (hc : 0 < c) :
    Tendsto (VerticalContour.horizontalIntegral (fun z => F z / z) (-c) c)
      (cocompact ℝ) (𝓝 0) := by
  obtain ⟨K,L,hK,hb⟩ := hbound c hc.le
  have hlarge : ∀ᶠ v : ℝ in cocompact ℝ, 1 ≤ |v| := by
    filter_upwards [(isCompact_Icc : IsCompact (Set.Icc (-1 : ℝ) 1)).compl_mem_cocompact] with v hv
    simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hv
    rcases hv with hv | hv
    · have := neg_le_abs v; linarith
    · have := le_abs_self v; linarith
  apply squeeze_zero_norm' (a := fun v => K * GaussianMellinComplement.envelope j 0 L v * |c - -c|) ?_ (by
    simpa using ((GaussianMellinComplement.envelope_tendsto j 0 L hj).const_mul K).mul_const |c - -c|)
  filter_upwards [hlarge] with v hv
  apply VerticalContour.norm_horizontalIntegral_le (fun z => F z / z) (-c) c v
    (fun v => K * GaussianMellinComplement.envelope j 0 L v)
  intro x hx
  have hxc : |x| ≤ c := by
    apply abs_le.mpr
    simpa only [Set.uIcc_of_le (by linarith : -c ≤ c), Set.mem_Icc] using hx
  have h := hb ((x : ℂ) + (v : ℂ) * I) (by simpa using hxc)
  have hz : 1 ≤ ‖(x : ℂ) + (v : ℂ) * I‖ := hv.trans (by
    simpa using Complex.abs_im_le_norm ((x : ℂ) + (v : ℂ) * I))
  simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, mul_one, mul_zero,
    add_zero, zero_add] at h
  rw [norm_div]
  exact (div_le_self (norm_nonneg _) hz).trans h

/-- Evenness identifies the negative contour with the negative of the positive contour. -/
theorem negative_line_reflection (F : ℂ → ℂ) (heven : ∀ z, F (-z) = F z) (c : ℝ) :
    VerticalContour.verticalIntegral (fun z => F z / z) (-c) =
      -VerticalContour.verticalIntegral (fun z => F z / z) c := by
  unfold VerticalContour.verticalIntegral
  have he (v : ℝ) : F (((-c : ℝ) : ℂ) + (v : ℂ) * I) /
      (((-c : ℝ) : ℂ) + (v : ℂ) * I) =
      -(F ((c : ℂ) + ((-v : ℝ) : ℂ) * I) /
        ((c : ℂ) + ((-v : ℝ) : ℂ) * I)) := by
    have harg : (((-c : ℝ) : ℂ) + (v : ℂ) * I) =
        -((c : ℂ) + ((-v : ℝ) : ℂ) * I) := by push_cast; ring
    rw [harg, heven, div_neg]
  simp_rw [he]
  rw [integral_neg]
  congr 1
  exact integral_neg_eq_self (fun v : ℝ => F ((c : ℂ) + (v : ℂ) * I) /
    ((c : ℂ) + (v : ℂ) * I)) volume

/-- Even entire Gaussian kernels have an exact absolutely convergent residue identity. -/
lemma value_zero_eq_line_integral (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (heven : ∀ z, F (-z) = F z) (j : ℕ) (hj : 1 ≤ j)
    (hbound : GaussianStripBound F j) (c : ℝ) (hc : 0 < c) :
    F 0 = VerticalContour.verticalIntegral (fun z => F z/z) c / (Real.pi : ℂ) := by
  have h := VerticalResidue.vertical_residue_formula F hF c hc
    (integrable_kernel_div_vertical F hF j hj hbound c hc.ne')
    (by simpa only [Complex.ofReal_neg] using
      integrable_kernel_div_vertical F hF j hj hbound (-c) (neg_ne_zero.mpr hc.ne'))
    ((kernel_horizontal_tendsto F hF j hj hbound c hc).mono_left atTop_le_cocompact)
    ((kernel_horizontal_tendsto F hF j hj hbound c hc).mono_left atBot_le_cocompact)
  rw [negative_line_reflection F heven] at h
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  apply (eq_div_iff hpi).mpr
  linear_combination -h / 2

end DirichletWeylBound.EvenGaussianContour
