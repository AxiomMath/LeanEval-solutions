module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompletedKernel
public import LeanEval.DirichletWeyl.WeylBoundDraft.VerticalGrowth
public import LeanEval.DirichletWeyl.WeylBoundDraft.VerticalResidue
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.CompletedKernelGrowth

open Complex MeasureTheory Filter Set CompletedKernel
open scoped Topology

/-- The defining Gamma integral gives the elementary right-half-plane norm bound. -/
theorem norm_Gamma_le_real {z : ℂ} (hz : 0 < z.re) :
    ‖Complex.Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Complex.Gamma_eq_integral hz, Complex.GammaIntegral, Real.Gamma_eq_integral hz]
  apply norm_integral_le_of_norm_le (Real.GammaIntegral_convergent hz)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), Complex.norm_cpow_eq_rpow_re_of_pos hx,
    Complex.sub_re, Complex.one_re]
  exact le_rfl

/-- The archimedean real-Gamma factor is bounded using the positive real Gamma function. -/
theorem norm_GammaReal_le {z : ℂ} (hz : 0 < z.re) :
    ‖Complex.Gammaℝ z‖ ≤ Real.Gamma (z.re / 2) := by
  rw [Complex.Gammaℝ_def, norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
  have hp : Real.pi ^ ((-z / 2).re) ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi])
    simp only [div_ofNat_re, neg_re]
    linarith
  have hg := norm_Gamma_le_real (z := z / 2) (by simpa using half_pos hz)
  simpa only [one_mul, div_ofNat_re] using mul_le_mul hp hg (norm_nonneg _) zero_le_one

/-- A compact positive-real Gamma bound controls both character parities. -/
theorem exists_gammaFactor_bound (R : ℝ) (_hR : 1 ≤ R) :
    ∃ K : ℝ, 0 < K ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ),
      (1 / 2 : ℝ) ≤ s.re → s.re ≤ R → ‖χ.gammaFactor s‖ ≤ K := by
  have hc : ContinuousOn Real.Gamma (Set.Icc (1 / 4) ((R + 1) / 2)) :=
    Real.differentiableOn_Gamma_Ioi.continuousOn.mono (by intro x hx; change 0 < x; linarith [hx.1])
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max 1 K, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro q χ s hs0 hs1
  have hb (z : ℂ) (hz0 : (1 / 2 : ℝ) ≤ z.re) (hz1 : z.re ≤ R + 1) :
      ‖Complex.Gammaℝ z‖ ≤ max 1 K := by
    calc
      _ ≤ Real.Gamma (z.re / 2) := norm_GammaReal_le (by linarith)
      _ ≤ ‖Real.Gamma (z.re / 2)‖ := le_abs_self _
      _ ≤ K := hK _ ⟨by linarith, by linarith⟩
      _ ≤ _ := le_max_right _ _
  classical
  unfold DirichletCharacter.gammaFactor
  split_ifs
  · exact hb s hs0 (by linarith)
  · apply hb (s + 1) <;> simp only [add_re, one_re] <;> linarith

variable {q : ℕ} [NeZero q]

/-- Right-half-plane linear growth of the actual conductor-normalized completion. -/
theorem exists_right_strip_growth (R : ℝ) (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ s : ℂ,
      (1 / 2 : ℝ) ≤ s.re → s.re ≤ R →
      ‖normalizedCompleted χ s‖ ≤ C * (1 + |s.im|) := by
  obtain ⟨K, hK, hgamma⟩ := exists_gammaFactor_bound R hR
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  refine ⟨(q : ℝ) ^ (R / 2) * K * (2 * q * (R + 1)), by positivity, ?_⟩
  intro χ hχ s hs0 hs1
  have hp : ‖(q : ℂ) ^ (s / 2)‖ ≤ (q : ℝ) ^ (R / 2) := by
    rw [Complex.norm_natCast_cpow_of_pos (NeZero.pos q)]
    exact Real.rpow_le_rpow_of_exponent_le hq1 (by simp only [div_ofNat_re]; linarith)
  have hnorm : ‖s‖ ≤ (R + 1) * (1 + |s.im|) := by
    have hn := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_nonneg (by linarith : 0 ≤ s.re)] at hn
    nlinarith [abs_nonneg s.im]
  have hL := norm_LFunction_le_modulus_mul_norm_div χ hχ (by norm_num : (0 : ℝ) < 1 / 2) hs0
  have hL' : ‖χ.LFunction s‖ ≤ (2 * q * (R + 1)) * (1 + |s.im|) := by
    nlinarith [mul_le_mul_of_nonneg_left hnorm hq.le]
  rw [normalizedCompleted_eq χ (by linarith), normalization, norm_mul, norm_mul]
  calc
    _ ≤ ((q : ℝ) ^ (R / 2) * K) * ((2 * q * (R + 1)) * (1 + |s.im|)) :=
      mul_le_mul (mul_le_mul hp (hgamma χ s hs0 hs1) (norm_nonneg _) (by positivity))
        hL' (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- Functional-equation reflection extends genuine linear growth to every finite strip. -/
theorem exists_strip_growth (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hne : χ ≠ 1) (R : ℝ) (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, |s.re| ≤ R →
      ‖normalizedCompleted χ s‖ ≤ C * (1 + |s.im|) := by
  obtain ⟨C, hC, hbound⟩ := exists_right_strip_growth (q := q) (R + 1) (by linarith)
  refine ⟨C, hC, ?_⟩
  intro s hs
  rcases le_total (1 / 2 : ℝ) s.re with hright | hleft
  · exact hbound χ hne s hright (by linarith [(abs_le.mp hs).2])
  · have hi : χ⁻¹ ≠ 1 := inv_ne_one.mpr hne
    have hb := hbound χ⁻¹ hi (1 - s) (by simp only [sub_re, one_re]; linarith)
      (by simp only [sub_re, one_re]; linarith [(abs_le.mp hs).1])
    have he := normalizedCompleted_one_sub χ hχ (1 - s)
    rw [sub_sub_cancel] at he
    rw [he, norm_mul, norm_rootNumber χ hχ, one_mul]
    simpa only [sub_im, one_im, zero_sub, abs_neg] using hb

noncomputable def gaussianEnvelope (v : ℝ) : ℝ := (1 + |v|) * Real.exp (-(v ^ 2))

theorem gaussianEnvelope_nonneg (v : ℝ) : 0 ≤ gaussianEnvelope v := by
  unfold gaussianEnvelope
  positivity

theorem integrable_gaussianEnvelope : Integrable gaussianEnvelope := by
  have h0 := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
  have h1 := (integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).norm
  refine (h0.add h1).congr (Filter.Eventually.of_forall fun v => ?_)
  simp only [gaussianEnvelope, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
    neg_one_mul, Pi.add_apply]
  ring

theorem gaussianEnvelope_tendsto : Tendsto gaussianEnvelope (cocompact ℝ) (𝓝 0) := by
  have h0 := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (by norm_num : (0 : ℝ) < 1) 0
  have h1 := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (by norm_num : (0 : ℝ) < 1) 1
  change Tendsto (fun v : ℝ => (1 + |v|) * Real.exp (-(v ^ 2))) (cocompact ℝ) (𝓝 0)
  have h := h0.add h1
  rw [add_zero] at h
  refine h.congr fun v => ?_
  simp only [Real.rpow_zero, Real.rpow_one, one_mul, neg_one_mul]
  ring

/-- The actual completed kernel has a polynomial-Gaussian majorant on every finite strip. -/
theorem exists_kernel_majorant (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hne : χ ≠ 1) (t c : ℝ) (hc : 0 ≤ c) :
    ∃ K : ℝ, 0 < K ∧ ∀ z : ℂ, |z.re| ≤ c →
      ‖kernel χ t z‖ ≤ K * gaussianEnvelope z.im := by
  obtain ⟨C, hC, hbound⟩ := exists_strip_growth χ hχ hne (c + 1) (by linarith)
  have hd : 0 < ‖normalization χ (centralPoint t)‖ :=
    norm_pos_iff.mpr (normalization_ne_zero χ (by rw [central_re]; norm_num))
  refine ⟨C * (1 + |t|) / ‖normalization χ (centralPoint t)‖ * Real.exp (c ^ 2),
    by positivity, ?_⟩
  intro z hz
  have hs : |(centralPoint t + z).re| ≤ c + 1 := by
    rw [add_re, central_re]
    have ha := abs_add_le (1 / 2 : ℝ) z.re
    norm_num at ha
    linarith
  have hn := hbound (centralPoint t + z) hs
  have hi : (centralPoint t + z).im = t + z.im := by simp [centralPoint]
  rw [hi] at hn
  have hn' : ‖normalizedCompleted χ (centralPoint t + z)‖ ≤
      C * (1 + |t|) * (1 + |z.im|) := by
    have hab := abs_add_le t z.im
    have habC := mul_le_mul_of_nonneg_left hab hC.le
    have hcross := mul_nonneg hC.le (mul_nonneg (abs_nonneg t) (abs_nonneg z.im))
    nlinarith
  have he : ‖Complex.exp (z ^ 2)‖ ≤ Real.exp (c ^ 2) * Real.exp (-(z.im ^ 2)) := by
    rw [Complex.norm_exp, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsq : z.re ^ 2 ≤ c ^ 2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg z.re) hc).mpr hz
    simp only [pow_two, mul_re]
    nlinarith
  rw [kernel, norm_mul, norm_div]
  calc
    _ ≤ (C * (1 + |t|) * (1 + |z.im|) / ‖normalization χ (centralPoint t)‖) *
        (Real.exp (c ^ 2) * Real.exp (-(z.im ^ 2))) :=
      mul_le_mul (div_le_div_of_nonneg_right hn' hd.le) he (norm_nonneg _) (by positivity)
    _ = _ := by unfold gaussianEnvelope; ring

/-- Every noncentral vertical line gives an absolutely integrable kernel quotient. -/
theorem integrable_kernel_div_vertical (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hne : χ ≠ 1) (t x : ℝ) (hx : x ≠ 0) :
    Integrable (fun v : ℝ => kernel χ t ((x : ℂ) + (v : ℂ) * I) /
      ((x : ℂ) + (v : ℂ) * I)) := by
  obtain ⟨K, hK, hbound⟩ := exists_kernel_majorant χ hχ hne t |x| (abs_nonneg x)
  have hxpos : 0 < |x| := abs_pos.mpr hx
  have hnz (v : ℝ) : (x : ℂ) + (v : ℂ) * I ≠ 0 := by
    intro h
    apply hx
    simpa using congrArg Complex.re h
  have hcont : Continuous (fun v : ℝ => kernel χ t ((x : ℂ) + (v : ℂ) * I) /
      ((x : ℂ) + (v : ℂ) * I)) :=
    (((differentiable_kernel χ hne t).continuous.comp (by fun_prop)).div
      (by fun_prop) hnz)
  apply (integrable_gaussianEnvelope.const_mul (K / |x|)).mono' hcont.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro v
  have hb := hbound ((x : ℂ) + (v : ℂ) * I) (by simp)
  have hz : |x| ≤ ‖(x : ℂ) + (v : ℂ) * I‖ := by
    simpa using Complex.abs_re_le_norm ((x : ℂ) + (v : ℂ) * I)
  simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, mul_one, mul_zero,
    add_zero, zero_add] at hb
  rw [norm_div]
  calc
    _ ≤ (K * gaussianEnvelope v) / ‖(x : ℂ) + (v : ℂ) * I‖ :=
      div_le_div_of_nonneg_right hb (norm_nonneg _)
    _ ≤ (K * gaussianEnvelope v) / |x| :=
      div_le_div_of_nonneg_left (mul_nonneg hK.le (gaussianEnvelope_nonneg v)) hxpos hz
    _ = (K / |x|) * gaussianEnvelope v := by ring

/-- Both horizontal contour tails decay, proved simultaneously along the cocompact filter. -/
theorem kernel_horizontal_tendsto (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hne : χ ≠ 1) (t c : ℝ) (hc : 0 < c) :
    Tendsto (VerticalContour.horizontalIntegral (fun z => kernel χ t z / z) (-c) c)
      (cocompact ℝ) (𝓝 0) := by
  obtain ⟨K, hK, hbound⟩ := exists_kernel_majorant χ hχ hne t c hc.le
  have hlarge : ∀ᶠ v : ℝ in cocompact ℝ, 1 ≤ |v| := by
    filter_upwards [(isCompact_Icc : IsCompact (Set.Icc (-1 : ℝ) 1)).compl_mem_cocompact] with v hv
    simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hv
    rcases hv with hv | hv
    · have := neg_le_abs v; linarith
    · have := le_abs_self v; linarith
  apply squeeze_zero_norm' (a := fun v => K * gaussianEnvelope v * |c - -c|) ?_ (by
    simpa using (gaussianEnvelope_tendsto.const_mul K).mul_const |c - -c|)
  filter_upwards [hlarge] with v hv
  apply VerticalContour.norm_horizontalIntegral_le (fun z => kernel χ t z / z) (-c) c v
    (fun v => K * gaussianEnvelope v)
  intro x hx
  have hxc : |x| ≤ c := by
    apply abs_le.mpr
    simpa only [Set.uIcc_of_le (by linarith : -c ≤ c), Set.mem_Icc] using hx
  have hb := hbound ((x : ℂ) + (v : ℂ) * I) (by simpa using hxc)
  have hz : 1 ≤ ‖(x : ℂ) + (v : ℂ) * I‖ := hv.trans (by
    simpa using Complex.abs_im_le_norm ((x : ℂ) + (v : ℂ) * I))
  simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, mul_one, mul_zero,
    add_zero, zero_add] at hb
  rw [norm_div]
  exact (div_le_self (norm_nonneg _) hz).trans hb

/-- The upper horizontal edge has zero limit. -/
theorem kernel_horizontal_tendsto_atTop (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hne : χ ≠ 1) (t c : ℝ) (hc : 0 < c) :
    Tendsto (VerticalContour.horizontalIntegral (fun z => kernel χ t z / z) (-c) c)
      atTop (𝓝 0) :=
  (kernel_horizontal_tendsto χ hχ hne t c hc).mono_left atTop_le_cocompact

/-- The lower horizontal edge has zero limit. -/
theorem kernel_horizontal_tendsto_atBot (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hne : χ ≠ 1) (t c : ℝ) (hc : 0 < c) :
    Tendsto (VerticalContour.horizontalIntegral (fun z => kernel χ t z / z) (-c) c)
      atBot (𝓝 0) :=
  (kernel_horizontal_tendsto χ hχ hne t c hc).mono_left atBot_le_cocompact

/-- A direct residue-formula consumer with every improper contour hypothesis discharged. -/
theorem kernel_vertical_residue (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hne : χ ≠ 1) (t c : ℝ) (hc : 0 < c) :
    VerticalContour.verticalIntegral (fun z => kernel χ t z / z) c -
      VerticalContour.verticalIntegral (fun z => kernel χ t z / z) (-c) =
        (2 * Real.pi : ℂ) * χ.LFunction (centralPoint t) := by
  simpa only [kernel_zero] using VerticalResidue.vertical_residue_formula
    (kernel χ t) (differentiable_kernel χ hne t) c hc
    (integrable_kernel_div_vertical χ hχ hne t c (ne_of_gt hc))
    (by simpa only [Complex.ofReal_neg] using
      integrable_kernel_div_vertical χ hχ hne t (-c) (neg_ne_zero.mpr (ne_of_gt hc)))
    (kernel_horizontal_tendsto_atTop χ hχ hne t c hc)
    (kernel_horizontal_tendsto_atBot χ hχ hne t c hc)

end DirichletWeylBound.CompletedKernelGrowth
