module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompletedKernelGrowth
public import LeanEval.DirichletWeyl.WeylBoundDraft.ZetaTruncation
public import Mathlib.NumberTheory.LSeries.RiemannZeta

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.ZetaAFEKernel

open Complex CompletedKernel MeasureTheory Filter
open scoped Topology

/-- The entire completion obtained by explicitly cancelling both completed-zeta poles. -/
noncomputable def entireXi (w : ℂ) : ℂ :=
  w * (1 - w) * completedRiemannZeta₀ w - 1

theorem differentiable_entireXi : Differentiable ℂ entireXi := by
  exact ((differentiable_id.mul ((differentiable_const (1 : ℂ)).sub differentiable_id)).mul
    differentiable_completedZeta₀).sub_const 1

theorem entireXi_one_sub (w : ℂ) : entireXi (1 - w) = entireXi w := by
  simp only [entireXi, completedRiemannZeta₀_one_sub]
  ring

theorem entireXi_eq (w : ℂ) (hw0 : w ≠ 0) (hw1 : w ≠ 1) :
    entireXi w = w * (1 - w) * completedRiemannZeta w := by
  have hw : 1 - w ≠ 0 := sub_ne_zero.mpr hw1.symm
  rw [entireXi, completedRiemannZeta_eq]
  field_simp
  ring

theorem central_ne_zero (t : ℝ) : centralPoint t ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  norm_num [central_re] at this

theorem central_ne_one (t : ℝ) : centralPoint t ≠ 1 := by
  intro h
  have := congrArg Complex.re h
  norm_num [central_re] at this

theorem one_sub_central_ne_zero (t : ℝ) : 1 - centralPoint t ≠ 0 :=
  sub_ne_zero.mpr (central_ne_one t).symm

theorem central_gamma_ne_zero (t : ℝ) : Gammaℝ (centralPoint t) ≠ 0 :=
  Gammaℝ_ne_zero_of_re_pos (by rw [central_re]; norm_num)

/-- An entire Gaussian kernel whose even polynomial cancels both completed-zeta poles. -/
noncomputable def kernel (t : ℝ) (z : ℂ) : ℂ :=
  entireXi (centralPoint t + z) * (centralPoint t - z) * (1 - centralPoint t + z) /
    (centralPoint t ^ 2 * (1 - centralPoint t) ^ 2 * Gammaℝ (centralPoint t)) * exp (z ^ 2)

noncomputable def reflectionFactor (t : ℝ) : ℂ :=
  Gammaℝ (1 - centralPoint t) / Gammaℝ (centralPoint t)

theorem differentiable_kernel (t : ℝ) : Differentiable ℂ (kernel t) := by
  exact ((((differentiable_entireXi.comp ((differentiable_const (centralPoint t)).add differentiable_id)).mul
    ((differentiable_const (centralPoint t)).sub differentiable_id)).mul
    ((differentiable_const (1 - centralPoint t)).add differentiable_id)).div_const _).mul
    ((differentiable_id.pow 2).cexp)

theorem kernel_zero (t : ℝ) : kernel t 0 = riemannZeta (centralPoint t) := by
  have hs0 := central_ne_zero t
  have hs1 := central_ne_one t
  have hs' := one_sub_central_ne_zero t
  have hg := central_gamma_ne_zero t
  simp only [kernel, add_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), exp_zero, mul_one]
  rw [entireXi_eq _ hs0 hs1, riemannZeta_def_of_ne_zero hs0]
  field_simp

theorem norm_reflectionFactor (t : ℝ) : ‖reflectionFactor t‖ = 1 := by
  have he : 1 - centralPoint t = starRingEnd ℂ (centralPoint t) := by
    rw [central_reflection, central_conj]
  rw [reflectionFactor, he, gammaReal_conj, norm_div, norm_conj,
    div_self (norm_ne_zero_iff.mpr (central_gamma_ne_zero t))]

theorem kernel_reflection (t : ℝ) (z : ℂ) :
    kernel t (-z) = reflectionFactor t * kernel (-t) z := by
  have hs0 := central_ne_zero t
  have hs' := one_sub_central_ne_zero t
  have hg := central_gamma_ne_zero t
  have hg' : Gammaℝ (1 - centralPoint t) ≠ 0 := by
    rw [central_reflection]
    exact central_gamma_ne_zero (-t)
  have he : entireXi (centralPoint t + -z) = entireXi ((1 - centralPoint t) + z) := by
    rw [← entireXi_one_sub ((1 - centralPoint t) + z)]
    congr 1
    ring
  rw [kernel, he, reflectionFactor, kernel, ← central_reflection t, neg_sq]
  simp only [sub_sub_cancel]
  field_simp [hs0, hs', hg, hg']
  ring

/-- The factorization is valid whenever the shifted Gamma factor is nonzero. -/
theorem kernel_right_expression_of_gamma_ne_zero (t : ℝ) (z : ℂ)
    (hz0 : centralPoint t + z ≠ 0) (hz1 : centralPoint t + z ≠ 1)
    (hgz : Gammaℝ (centralPoint t + z) ≠ 0) :
    kernel t z = exp (z ^ 2) * (1 - z ^ 2 / centralPoint t ^ 2) *
      (1 - z ^ 2 / (1 - centralPoint t) ^ 2) *
      Gammaℝ (centralPoint t + z) / Gammaℝ (centralPoint t) *
      riemannZeta (centralPoint t + z) := by
  have hs0 := central_ne_zero t
  have hs' := one_sub_central_ne_zero t
  have hg := central_gamma_ne_zero t
  rw [kernel, entireXi_eq _ hz0 hz1, riemannZeta_def_of_ne_zero hz0]
  field_simp
  ring

/-- In the positive half-plane only the completed-zeta pole at one must be excluded. -/
theorem kernel_right_expression (t : ℝ) (z : ℂ)
    (hz : 0 < (centralPoint t + z).re) (hz1 : centralPoint t + z ≠ 1) :
    kernel t z = exp (z ^ 2) * (1 - z ^ 2 / centralPoint t ^ 2) *
      (1 - z ^ 2 / (1 - centralPoint t) ^ 2) *
      Gammaℝ (centralPoint t + z) / Gammaℝ (centralPoint t) *
      riemannZeta (centralPoint t + z) := by
  apply kernel_right_expression_of_gamma_ne_zero t z ?_ hz1 (Gammaℝ_ne_zero_of_re_pos hz)
  intro he
  simp [he] at hz

/-- On the positive half-plane Xi also equals a product with the pole-removed zeta function. -/
theorem entireXi_eq_regularized {s : ℂ} (hs : 0 < s.re) :
    entireXi s = -s * Gammaℝ s * riemannZeta₁ s := by
  by_cases hs1 : s = 1
  · subst s
    simp [entireXi, riemannZeta₁_one, Gammaℝ_one]
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs
  have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hg : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs
  have hz : riemannZeta₁ s = (s - 1) * riemannZeta s := by
    rw [riemannZeta_eq_inv_sub_mul hs1]
    field_simp
  rw [entireXi_eq s hs0 hs1, hz, riemannZeta_def_of_ne_zero hs0]
  field_simp
  ring

/-- The first genuine Euler truncation gives quadratic growth of pole-removed zeta. -/
theorem norm_regularized_zeta_le {s : ℂ} (hs : (1 / 2 : ℝ) ≤ s.re) :
    ‖riemannZeta₁ s‖ ≤ 3 * (1 + ‖s‖) ^ 2 := by
  have hspos : 0 < s.re := by linarith
  have hr : ‖ZetaTruncation.remainder 1 s‖ ≤ 2 := by
    have hb := ZetaTruncation.norm_remainder_le (N := 1) (by norm_num) hspos
    norm_num only [Real.one_rpow] at hb
    exact hb.trans ((div_le_iff₀ hspos).mpr (by linarith))
  have he : riemannZeta₁ s = (s - 1) * (1 - s * ZetaTruncation.remainder 1 s) + 1 := by
    rw [ZetaTruncation.regularized_zeta_eq (N := 1) (by norm_num) hspos]
    simp [ZetaTruncation.regularizedApprox, ZetaTruncation.partialSum]
  rw [he]
  calc
    _ ≤ ‖s - 1‖ * ‖1 - s * ZetaTruncation.remainder 1 s‖ + 1 := by
      simpa only [norm_mul, norm_one] using norm_add_le ((s - 1) * (1 - s * ZetaTruncation.remainder 1 s)) 1
    _ ≤ (‖s‖ + 1) * (1 + ‖s‖ * 2) + 1 := by
      apply add_le_add _ le_rfl
      apply mul_le_mul
      · simpa only [norm_one] using norm_sub_le s 1
      · calc
          _ ≤ 1 + ‖s‖ * ‖ZetaTruncation.remainder 1 s‖ := by
            simpa only [norm_one, norm_mul] using norm_sub_le (1 : ℂ) (s * ZetaTruncation.remainder 1 s)
          _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hr (norm_nonneg s)]
      · exact norm_nonneg _
      · positivity
    _ ≤ _ := by nlinarith [norm_nonneg s]

/-- The entire zeta completion has polynomial growth on every fixed right strip. -/
theorem exists_entireXi_right_growth (R : ℝ) (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ R →
      ‖entireXi s‖ ≤ C * (1 + |s.im|) ^ 3 := by
  obtain ⟨K, hK, hbound⟩ := CompletedKernelGrowth.exists_gammaFactor_bound R hR
  have heven : (1 : DirichletCharacter ℂ 1).Even := by
    change (1 : DirichletCharacter ℂ 1) (-1) = 1
    rw [show (-1 : ZMod 1) = 1 from Subsingleton.elim _ _]
    exact map_one _
  refine ⟨3 * K * (R + 1) ^ 3, by positivity, ?_⟩
  intro s hs0 hs1
  have hgamma : ‖Gammaℝ s‖ ≤ K := by
    simpa only [DirichletCharacter.gammaFactor, ite_eq_left heven] using hbound (1 : DirichletCharacter ℂ 1) s hs0 hs1
  have hnorm : 1 + ‖s‖ ≤ (R + 1) * (1 + |s.im|) := by
    have hn := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_nonneg (by linarith : 0 ≤ s.re)] at hn
    nlinarith [abs_nonneg s.im]
  rw [entireXi_eq_regularized (by linarith), norm_mul, norm_mul, norm_neg]
  calc
    _ ≤ (1 + ‖s‖) * K * (3 * (1 + ‖s‖) ^ 2) := by
      apply mul_le_mul
      · exact mul_le_mul (by linarith) hgamma (norm_nonneg _) (by positivity)
      · exact norm_regularized_zeta_le hs0
      · exact norm_nonneg _
      · positivity
    _ = (3 * K) * (1 + ‖s‖) ^ 3 := by ring
    _ ≤ (3 * K) * ((R + 1) * (1 + |s.im|)) ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hnorm 3) (by positivity)
    _ = _ := by ring

/-- Pole cancellation and the functional equation give polynomial growth on every finite strip. -/
theorem exists_entireXi_strip_growth (R : ℝ) (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, |s.re| ≤ R → ‖entireXi s‖ ≤ C * (1 + |s.im|) ^ 3 := by
  obtain ⟨C, hC, hbound⟩ := exists_entireXi_right_growth (R + 1) (by linarith)
  refine ⟨C, hC, ?_⟩
  intro s hs
  rcases le_total (1 / 2 : ℝ) s.re with hr | hl
  · exact hbound s hr (by linarith [(abs_le.mp hs).2])
  · have hb := hbound (1 - s) (by simp only [sub_re, one_re]; linarith)
      (by simp only [sub_re, one_re]; linarith [(abs_le.mp hs).1])
    simpa only [entireXi_one_sub, sub_im, one_im, zero_sub, abs_neg] using hb

noncomputable def gaussianEnvelope (v : ℝ) : ℝ :=
  (1 + |v| ^ 5) * Real.exp (-(v ^ 2))

theorem gaussianEnvelope_nonneg (v : ℝ) : 0 ≤ gaussianEnvelope v := by
  unfold gaussianEnvelope
  positivity

theorem integrable_gaussianEnvelope : Integrable gaussianEnvelope := by
  have h0 := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
  have h5 := (integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (-1 : ℝ) < 5)).norm
  refine (h0.add h5).congr (Filter.Eventually.of_forall fun v => ?_)
  symm
  simp only [gaussianEnvelope, Pi.add_apply, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.exp_pos _), Real.rpow_ofNat, abs_pow, neg_one_mul]
  ring

theorem gaussianEnvelope_tendsto : Tendsto gaussianEnvelope (cocompact ℝ) (𝓝 0) := by
  have h0 := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (by norm_num : (0 : ℝ) < 1) 0
  have h5 := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (by norm_num : (0 : ℝ) < 1) 5
  change Tendsto (fun v : ℝ => (1 + |v| ^ 5) * Real.exp (-(v ^ 2))) (cocompact ℝ) (𝓝 0)
  convert h0.add h5 using 1
  · ext v
    simp only [Real.rpow_zero, Real.rpow_ofNat, one_mul, neg_one_mul]
    ring
  · norm_num

/-- A fifth-degree polynomial-Gaussian bound for the pole-cancelled zeta kernel. -/
theorem exists_kernel_majorant (t c : ℝ) (hc : 0 ≤ c) :
    ∃ K : ℝ, 0 < K ∧ ∀ z : ℂ, |z.re| ≤ c → ‖kernel t z‖ ≤ K * gaussianEnvelope z.im := by
  obtain ⟨C, hC, hbound⟩ := exists_entireXi_strip_growth (c + 1) (by linarith)
  let B : ℝ := 1 + ‖centralPoint t‖ + ‖1 - centralPoint t‖ + c
  have hB : 0 < B := by dsimp [B]; positivity
  let D : ℝ := ‖centralPoint t ^ 2 * (1 - centralPoint t) ^ 2 * Gammaℝ (centralPoint t)‖
  have hD : 0 < D := norm_pos_iff.mpr (mul_ne_zero
    (mul_ne_zero (pow_ne_zero _ (central_ne_zero t)) (pow_ne_zero _ (one_sub_central_ne_zero t)))
    (central_gamma_ne_zero t))
  refine ⟨16 * (C * (1 + |t|) ^ 3 * B ^ 2 / D * Real.exp (c ^ 2)), by positivity, ?_⟩
  intro z hz
  have hs : |(centralPoint t + z).re| ≤ c + 1 := by
    rw [add_re, central_re]
    have ha := abs_add_le (1 / 2 : ℝ) z.re
    norm_num at ha
    linarith
  have hi : (centralPoint t + z).im = t + z.im := by simp [centralPoint]
  have hphase : 1 + |t + z.im| ≤ (1 + |t|) * (1 + |z.im|) := by
    nlinarith [abs_add_le t z.im, mul_nonneg (abs_nonneg t) (abs_nonneg z.im)]
  have hXi : ‖entireXi (centralPoint t + z)‖ ≤
      C * (1 + |t|) ^ 3 * (1 + |z.im|) ^ 3 := by
    have hb := hbound (centralPoint t + z) hs
    rw [hi] at hb
    exact hb.trans (by
      have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hphase 3) hC.le
      simpa only [mul_pow, mul_assoc] using hh)
  have hnz : ‖z‖ ≤ c + |z.im| := (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith)
  have hprod : (‖centralPoint t‖ + ‖1 - centralPoint t‖ + c) * |z.im| ≥ 0 := by positivity
  have hleft : ‖centralPoint t - z‖ ≤ B * (1 + |z.im|) := by
    have hh := norm_sub_le (centralPoint t) z
    dsimp [B]
    nlinarith [norm_nonneg (1 - centralPoint t)]
  have hright : ‖1 - centralPoint t + z‖ ≤ B * (1 + |z.im|) := by
    have hh := norm_add_le (1 - centralPoint t) z
    dsimp [B]
    nlinarith [norm_nonneg (centralPoint t)]
  have he : ‖exp (z ^ 2)‖ ≤ Real.exp (c ^ 2) * Real.exp (-(z.im ^ 2)) := by
    rw [Complex.norm_exp, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsq : z.re ^ 2 ≤ c ^ 2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg z.re) hc).mpr hz
    simp only [pow_two, mul_re]
    nlinarith
  have hpoly : (1 + |z.im|) ^ 5 ≤ 16 * (1 + |z.im| ^ 5) := by
    have hp := add_pow_le (by norm_num : (0 : ℝ) ≤ 1) (abs_nonneg z.im) 5
    norm_num at hp
    exact hp
  rw [kernel, norm_mul, norm_div, norm_mul, norm_mul]
  change _ ≤ _
  calc
    _ ≤ ((C * (1 + |t|) ^ 3 * (1 + |z.im|) ^ 3) *
        (B * (1 + |z.im|)) * (B * (1 + |z.im|)) / D) *
        (Real.exp (c ^ 2) * Real.exp (-(z.im ^ 2))) := by
      apply mul_le_mul _ he (norm_nonneg _) (by positivity)
      apply div_le_div_of_nonneg_right _ hD.le
      exact mul_le_mul (mul_le_mul hXi hleft (norm_nonneg _) (by positivity))
        hright (norm_nonneg _) (by positivity)
    _ = (C * (1 + |t|) ^ 3 * B ^ 2 / D * Real.exp (c ^ 2)) *
        ((1 + |z.im|) ^ 5 * Real.exp (-(z.im ^ 2))) := by ring
    _ ≤ (C * (1 + |t|) ^ 3 * B ^ 2 / D * Real.exp (c ^ 2)) *
        ((16 * (1 + |z.im| ^ 5)) * Real.exp (-(z.im ^ 2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpoly (by positivity)) (by positivity)
    _ = _ := by unfold gaussianEnvelope; ring

/-- Every noncentral vertical line gives an absolutely integrable kernel quotient. -/
theorem integrable_kernel_div_vertical (t x : ℝ) (hx : x ≠ 0) :
    Integrable (fun v : ℝ => kernel t ((x : ℂ) + (v : ℂ) * I) /
      ((x : ℂ) + (v : ℂ) * I)) := by
  obtain ⟨K, hK, hbound⟩ := exists_kernel_majorant t |x| (abs_nonneg x)
  have hxpos : 0 < |x| := abs_pos.mpr hx
  have hnz (v : ℝ) : (x : ℂ) + (v : ℂ) * I ≠ 0 := by
    intro h
    apply hx
    simpa using congrArg Complex.re h
  have hcont : Continuous (fun v : ℝ => kernel t ((x : ℂ) + (v : ℂ) * I) /
      ((x : ℂ) + (v : ℂ) * I)) :=
    (((differentiable_kernel t).continuous.comp (by fun_prop)).div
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
theorem kernel_horizontal_tendsto (t c : ℝ) (hc : 0 < c) :
    Tendsto (VerticalContour.horizontalIntegral (fun z => kernel t z / z) (-c) c)
      (cocompact ℝ) (𝓝 0) := by
  obtain ⟨K, hK, hbound⟩ := exists_kernel_majorant t c hc.le
  have hlarge : ∀ᶠ v : ℝ in cocompact ℝ, 1 ≤ |v| := by
    filter_upwards [(isCompact_Icc : IsCompact (Set.Icc (-1 : ℝ) 1)).compl_mem_cocompact] with v hv
    simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hv
    rcases hv with hv | hv
    · have := neg_le_abs v; linarith
    · have := le_abs_self v; linarith
  apply squeeze_zero_norm' (a := fun v => K * gaussianEnvelope v * |c - -c|) ?_ (by
    simpa using (gaussianEnvelope_tendsto.const_mul K).mul_const |c - -c|)
  filter_upwards [hlarge] with v hv
  apply VerticalContour.norm_horizontalIntegral_le (fun z => kernel t z / z) (-c) c v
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
theorem kernel_horizontal_tendsto_atTop (t c : ℝ) (hc : 0 < c) :
    Tendsto (VerticalContour.horizontalIntegral (fun z => kernel t z / z) (-c) c)
      atTop (𝓝 0) :=
  (kernel_horizontal_tendsto t c hc).mono_left atTop_le_cocompact

/-- The lower horizontal edge has zero limit. -/
theorem kernel_horizontal_tendsto_atBot (t c : ℝ) (hc : 0 < c) :
    Tendsto (VerticalContour.horizontalIntegral (fun z => kernel t z / z) (-c) c)
      atBot (𝓝 0) :=
  (kernel_horizontal_tendsto t c hc).mono_left atBot_le_cocompact

/-- A direct residue-formula consumer with every improper contour hypothesis discharged. -/
theorem kernel_vertical_residue (t c : ℝ) (hc : 0 < c) :
    VerticalContour.verticalIntegral (fun z => kernel t z / z) c -
      VerticalContour.verticalIntegral (fun z => kernel t z / z) (-c) =
        (2 * Real.pi : ℂ) * riemannZeta (centralPoint t) := by
  simpa only [kernel_zero] using VerticalResidue.vertical_residue_formula
    (kernel t) (differentiable_kernel t) c hc
    (integrable_kernel_div_vertical t c (ne_of_gt hc))
    (by simpa only [Complex.ofReal_neg] using
      integrable_kernel_div_vertical t (-c) (neg_ne_zero.mpr (ne_of_gt hc)))
    (kernel_horizontal_tendsto_atTop t c hc)
    (kernel_horizontal_tendsto_atBot t c hc)

noncomputable def rightPiece (t c : ℝ) : ℂ :=
  VerticalContour.verticalIntegral (fun z => kernel t z / z) c / (2 * Real.pi : ℂ)

theorem negative_line_reflection (t c : ℝ) :
    VerticalContour.verticalIntegral (fun z => kernel t z / z) (-c) =
      -reflectionFactor t * VerticalContour.verticalIntegral (fun z => kernel (-t) z / z) c := by
  unfold VerticalContour.verticalIntegral
  have he (v : ℝ) :
      kernel t (((-c : ℝ) : ℂ) + (v : ℂ) * I) / (((-c : ℝ) : ℂ) + (v : ℂ) * I) =
      -reflectionFactor t * (kernel (-t) ((c : ℂ) + ((-v : ℝ) : ℂ) * I) /
        ((c : ℂ) + ((-v : ℝ) : ℂ) * I)) := by
    have harg : (((-c : ℝ) : ℂ) + (v : ℂ) * I) =
        -((c : ℂ) + ((-v : ℝ) : ℂ) * I) := by push_cast; ring
    rw [harg, kernel_reflection t, div_neg]
    ring
  simp_rw [he]
  rw [integral_const_mul]
  congr 1
  exact integral_neg_eq_self (fun v : ℝ => kernel (-t) ((c : ℂ) + (v : ℂ) * I) /
    ((c : ℂ) + (v : ℂ) * I)) volume

/-- The exact two-piece contour identity for zeta with both completed poles cancelled. -/
theorem zeta_eq_two_pieces (t c : ℝ) (hc : 0 < c) :
    riemannZeta (centralPoint t) = rightPiece t c + reflectionFactor t * rightPiece (-t) c := by
  have h := kernel_vertical_residue t c hc
  rw [negative_line_reflection t c] at h
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (by positivity : (0 : ℝ) < 2 * Real.pi))
  unfold rightPiece
  field_simp
  linear_combination -h

theorem norm_zeta_le_two_pieces (t c : ℝ) (hc : 0 < c) :
    ‖riemannZeta (centralPoint t)‖ ≤ ‖rightPiece t c‖ + ‖rightPiece (-t) c‖ := by
  rw [zeta_eq_two_pieces t c hc]
  simpa only [norm_mul, norm_reflectionFactor, one_mul] using
    norm_add_le (rightPiece t c) (reflectionFactor t * rightPiece (-t) c)

end DirichletWeylBound.ZetaAFEKernel
