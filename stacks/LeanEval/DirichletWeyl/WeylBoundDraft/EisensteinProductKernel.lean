module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GL2AFEWeight
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompletedKernelGrowth
public import Mathlib.NumberTheory.LSeries.Nonvanishing

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.EisensteinProductKernel

open Complex MeasureTheory Filter Set CompletedKernel
open scoped Topology

variable {q : ℕ} [NeZero q]

/-- The genuine selected Eisenstein product of continued Dirichlet L-functions. -/
noncomputable def LProduct (χ : DirichletCharacter ℂ q) (t : ℝ) (s : ℂ) : ℂ :=
  χ.LFunction (s + I * (t : ℂ)) * χ⁻¹.LFunction (s - I * (t : ℂ))

/-- Its conductor-normalized completed product. -/
noncomputable def completedProduct (χ : DirichletCharacter ℂ q) (t : ℝ) (s : ℂ) : ℂ :=
  normalizedCompleted χ (s + I * (t : ℂ)) * normalizedCompleted χ⁻¹ (s - I * (t : ℂ))

theorem differentiable_completedProduct (χ : DirichletCharacter ℂ q) (hne : χ ≠ 1) (t : ℝ) :
    Differentiable ℂ (completedProduct χ t) := by
  unfold completedProduct
  exact ((differentiable_normalizedCompleted χ hne).comp (by fun_prop)).mul
    ((differentiable_normalizedCompleted χ⁻¹ (inv_ne_one.mpr hne)).comp (by fun_prop))

/-- The actual primitive root numbers of a character and its inverse multiply to one. -/
theorem rootNumber_mul_inverse (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    χ.rootNumber * χ⁻¹.rootNumber = 1 := by
  have hn : normalizedCompleted χ (2 : ℂ) ≠ 0 := by
    rw [normalizedCompleted_eq χ (by norm_num : 0 < (2 : ℂ).re)]
    exact mul_ne_zero (normalization_ne_zero χ (by norm_num))
      (χ.LFunction_ne_zero_of_one_le_re (.inr (by norm_num)) (by norm_num))
  have h := normalizedCompleted_one_sub χ hχ (1 - (2 : ℂ))
  rw [sub_sub_cancel, normalizedCompleted_one_sub χ⁻¹ hχ.inv, inv_inv] at h
  apply (mul_right_cancel₀ hn)
  simpa only [one_mul, mul_assoc] using h.symm

/-- Reflection has sign +1 for this genuine degree-two product. -/
theorem completedProduct_one_sub (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (t : ℝ) (s : ℂ) : completedProduct χ t (1 - s) = completedProduct χ t s := by
  have h₁ : 1 - s + I * (t : ℂ) = 1 - (s - I * (t : ℂ)) := by ring
  have h₂ : 1 - s - I * (t : ℂ) = 1 - (s + I * (t : ℂ)) := by ring
  rw [completedProduct, h₁, h₂, normalizedCompleted_one_sub χ hχ,
    normalizedCompleted_one_sub χ⁻¹ hχ.inv, inv_inv]
  calc
    _ = (χ.rootNumber * χ⁻¹.rootNumber) * completedProduct χ t s := by
      unfold completedProduct
      ring
    _ = _ := by rw [rootNumber_mul_inverse χ hχ, one_mul]

/-- At the center the selected product is the nonnegative square norm. -/
theorem LProduct_central (χ : DirichletCharacter ℂ q) (t : ℝ) :
    LProduct χ t (1 / 2) = (‖χ.LFunction (centralPoint t)‖ ^ 2 : ℝ) := by
  have hs : (1 / 2 : ℂ) - I * (t : ℂ) ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    norm_num at this
  have hconj : starRingEnd ℂ ((1 / 2 : ℂ) - I * (t : ℂ)) = centralPoint t := by
    simp [centralPoint, map_ofNat]
  rw [LProduct, LFunction_inv_eq_conj χ hs, hconj]
  change χ.LFunction (centralPoint t) * starRingEnd ℂ (χ.LFunction (centralPoint t)) = _
  rw [Complex.mul_conj, Complex.sq_norm]

noncomputable def normalizationProduct (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  normalization χ (centralPoint t) * normalization χ⁻¹ (centralPoint (-t))

theorem normalizationProduct_ne_zero (χ : DirichletCharacter ℂ q) (t : ℝ) :
    normalizationProduct χ t ≠ 0 := by
  exact mul_ne_zero (normalization_ne_zero χ (by rw [central_re]; norm_num))
    (normalization_ne_zero χ⁻¹ (by rw [central_re]; norm_num))

/-- The central Gaussian kernel is a power of two actual completed GL1 kernels. -/
noncomputable def kernel (χ : DirichletCharacter ℂ q) (j : ℕ) (t : ℝ) (z : ℂ) : ℂ :=
  (CompletedKernel.kernel χ t z * CompletedKernel.kernel χ⁻¹ (-t) z) ^ j

/-- Its Gaussian is exactly exp(2j z²), with the normalized completed product to power j. -/
theorem kernel_eq_completedProduct (χ : DirichletCharacter ℂ q) (j : ℕ) (t : ℝ) (z : ℂ) :
    kernel χ j t z =
      (completedProduct χ t (1 / 2 + z) / normalizationProduct χ t) ^ j *
        Complex.exp (((2 * j : ℕ) : ℂ) * z ^ 2) := by
  have h₁ : centralPoint t + z = (1 / 2 : ℂ) + z + I * (t : ℂ) := by
    unfold centralPoint
    ring
  have h₂ : centralPoint (-t) + z = (1 / 2 : ℂ) + z - I * (t : ℂ) := by
    unfold centralPoint
    push_cast
    ring
  have hexp : (Complex.exp (z ^ 2) * Complex.exp (z ^ 2)) ^ j =
      Complex.exp (((2 * j : ℕ) : ℂ) * z ^ 2) := by
    rw [← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  unfold kernel CompletedKernel.kernel
  calc
    _ = ((normalizedCompleted χ (centralPoint t + z) *
        normalizedCompleted χ⁻¹ (centralPoint (-t) + z)) /
        (normalization χ (centralPoint t) * normalization χ⁻¹ (centralPoint (-t))) *
        (Complex.exp (z ^ 2) * Complex.exp (z ^ 2))) ^ j := by congr 1; ring
    _ = _ := by rw [mul_pow, hexp, h₁, h₂]; rfl

theorem differentiable_kernel (χ : DirichletCharacter ℂ q) (hne : χ ≠ 1) (j : ℕ) (t : ℝ) :
    Differentiable ℂ (kernel χ j t) := by
  exact ((CompletedKernel.differentiable_kernel χ hne t).mul
    (CompletedKernel.differentiable_kernel χ⁻¹ (inv_ne_one.mpr hne) (-t))).pow j

theorem kernel_zero (χ : DirichletCharacter ℂ q) (j : ℕ) (t : ℝ) :
    kernel χ j t 0 = (‖χ.LFunction (centralPoint t)‖ ^ (2 * j) : ℝ) := by
  rw [kernel, CompletedKernel.kernel_zero, CompletedKernel.kernel_zero]
  have h : χ.LFunction (centralPoint t) * χ⁻¹.LFunction (centralPoint (-t)) =
      (‖χ.LFunction (centralPoint t)‖ ^ 2 : ℝ) := by
    simpa only [LProduct, centralPoint, Complex.ofReal_neg, mul_neg, sub_eq_add_neg] using
      LProduct_central χ t
  rw [h, ← Complex.ofReal_pow, ← pow_mul]

theorem kernel_even (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (j : ℕ) (t : ℝ) (z : ℂ) :
    kernel χ j t (-z) = kernel χ j t z := by
  rw [kernel_eq_completedProduct, kernel_eq_completedProduct]
  have harg : (1 / 2 : ℂ) + -z = 1 - (1 / 2 + z) := by ring
  rw [harg, completedProduct_one_sub χ hχ, neg_sq]

/-- The product kernel inherits a polynomial-Gaussian strip majorant from both GL1 factors. -/
theorem exists_kernel_majorant (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hne : χ ≠ 1) (j : ℕ) (t c : ℝ) (hc : 0 ≤ c) :
    ∃ K : ℝ, 0 < K ∧ ∀ z : ℂ, |z.re| ≤ c →
      ‖kernel χ j t z‖ ≤ K * GL2AFEWeight.envelope j (2 * j) z.im := by
  obtain ⟨A, hA, h₁⟩ := CompletedKernelGrowth.exists_kernel_majorant χ hχ hne t c hc
  obtain ⟨B, hB, h₂⟩ := CompletedKernelGrowth.exists_kernel_majorant χ⁻¹ hχ.inv
    (inv_ne_one.mpr hne) (-t) c hc
  refine ⟨(A * B) ^ j, by positivity, ?_⟩
  intro z hz
  have hg : CompletedKernelGrowth.gaussianEnvelope z.im ^ (2 * j) =
      (1 + |z.im|) ^ (2 * j) * Real.exp (-2 * (j : ℝ) * z.im ^ 2) := by
    rw [CompletedKernelGrowth.gaussianEnvelope, mul_pow, ← Real.exp_nat_mul]
    congr 1
    congr 1
    push_cast
    ring
  have he : Real.exp (-2 * (j : ℝ) * z.im ^ 2) ≤
      Real.exp (12 * (j : ℝ) * |z.im| - 2 * (j : ℝ) * z.im ^ 2) := by
    apply Real.exp_le_exp.mpr
    have h := mul_nonneg (show 0 ≤ 12 * (j : ℝ) by positivity) (abs_nonneg z.im)
    linarith
  rw [kernel, norm_pow, norm_mul]
  calc
    _ ≤ ((A * CompletedKernelGrowth.gaussianEnvelope z.im) *
        (B * CompletedKernelGrowth.gaussianEnvelope z.im)) ^ j :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul (h₁ z hz) (h₂ z hz)
        (norm_nonneg _) (mul_nonneg hA.le (CompletedKernelGrowth.gaussianEnvelope_nonneg _))) j
    _ = (A * B) ^ j * CompletedKernelGrowth.gaussianEnvelope z.im ^ (2 * j) := by
      rw [pow_mul, mul_pow, mul_pow, mul_pow]
      ring
    _ = (A * B) ^ j * ((1 + |z.im|) ^ (2 * j) * Real.exp (-2 * (j : ℝ) * z.im ^ 2)) := by rw [hg]
    _ ≤ _ := by
      unfold GL2AFEWeight.envelope
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity)

/-- Every noncentral vertical quotient integral is absolutely convergent. -/
theorem integrable_kernel_div_vertical (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hne : χ ≠ 1) (j : ℕ) (hj : 1 ≤ j) (t x : ℝ) (hx : x ≠ 0) :
    Integrable (fun v : ℝ => kernel χ j t ((x : ℂ) + (v : ℂ) * I) /
      ((x : ℂ) + (v : ℂ) * I)) := by
  obtain ⟨K, hK, hb⟩ := exists_kernel_majorant χ hχ hne j t |x| (abs_nonneg x)
  have hxpos : 0 < |x| := abs_pos.mpr hx
  have hnz (v : ℝ) : (x : ℂ) + (v : ℂ) * I ≠ 0 := by
    intro h
    apply hx
    simpa using congrArg Complex.re h
  have hcont : Continuous (fun v : ℝ => kernel χ j t ((x : ℂ) + (v : ℂ) * I) /
      ((x : ℂ) + (v : ℂ) * I)) :=
    (((differentiable_kernel χ hne j t).continuous.comp (by fun_prop)).div (by fun_prop) hnz)
  apply ((GL2AFEWeight.integrable_envelope j (2 * j) hj).const_mul (K / |x|)).mono'
    hcont.aestronglyMeasurable
  exact Eventually.of_forall fun v => by
    have h := hb ((x : ℂ) + (v : ℂ) * I) (by simp)
    have hz : |x| ≤ ‖(x : ℂ) + (v : ℂ) * I‖ := by
      simpa using Complex.abs_re_le_norm ((x : ℂ) + (v : ℂ) * I)
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, mul_one, mul_zero,
      add_zero, zero_add] at h
    rw [norm_div]
    calc
      _ ≤ (K * GL2AFEWeight.envelope j (2 * j) v) / ‖(x : ℂ) + (v : ℂ) * I‖ :=
        div_le_div_of_nonneg_right h (norm_nonneg _)
      _ ≤ (K * GL2AFEWeight.envelope j (2 * j) v) / |x| :=
        div_le_div_of_nonneg_left
          (mul_nonneg hK.le (GL2AFEWeight.envelope_nonneg _ _ _)) hxpos hz
      _ = _ := by ring

/-- The horizontal edges tend to zero at both ends of the strip. -/
theorem kernel_horizontal_tendsto (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hne : χ ≠ 1) (j : ℕ) (hj : 1 ≤ j) (t c : ℝ) (hc : 0 < c) :
    Tendsto (VerticalContour.horizontalIntegral (fun z => kernel χ j t z / z) (-c) c)
      (cocompact ℝ) (𝓝 0) := by
  obtain ⟨K, hK, hb⟩ := exists_kernel_majorant χ hχ hne j t c hc.le
  have hlarge : ∀ᶠ v : ℝ in cocompact ℝ, 1 ≤ |v| := by
    filter_upwards [(isCompact_Icc : IsCompact (Set.Icc (-1 : ℝ) 1)).compl_mem_cocompact] with v hv
    simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hv
    rcases hv with hv | hv
    · have := neg_le_abs v; linarith
    · have := le_abs_self v; linarith
  apply squeeze_zero_norm' (a := fun v => K * GL2AFEWeight.envelope j (2 * j) v * |c - -c|) ?_ (by
    simpa using ((GL2AFEWeight.envelope_tendsto j (2 * j) hj).const_mul K).mul_const |c - -c|)
  filter_upwards [hlarge] with v hv
  apply VerticalContour.norm_horizontalIntegral_le (fun z => kernel χ j t z / z) (-c) c v
    (fun v => K * GL2AFEWeight.envelope j (2 * j) v)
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
theorem negative_line_reflection (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (j : ℕ) (t c : ℝ) :
    VerticalContour.verticalIntegral (fun z => kernel χ j t z / z) (-c) =
      -VerticalContour.verticalIntegral (fun z => kernel χ j t z / z) c := by
  unfold VerticalContour.verticalIntegral
  have he (v : ℝ) : kernel χ j t (((-c : ℝ) : ℂ) + (v : ℂ) * I) /
      (((-c : ℝ) : ℂ) + (v : ℂ) * I) =
      -(kernel χ j t ((c : ℂ) + ((-v : ℝ) : ℂ) * I) /
        ((c : ℂ) + ((-v : ℝ) : ℂ) * I)) := by
    have harg : (((-c : ℝ) : ℂ) + (v : ℂ) * I) =
        -((c : ℂ) + ((-v : ℝ) : ℂ) * I) := by push_cast; ring
    rw [harg, kernel_even χ hχ, div_neg]
  simp_rw [he]
  rw [integral_neg]
  congr 1
  exact integral_neg_eq_self (fun v : ℝ => kernel χ j t ((c : ℂ) + (v : ℂ) * I) /
    ((c : ℂ) + (v : ℂ) * I)) volume

/-- The actual selected Eisenstein norm power has a one-piece Mellin-contour identity. -/
theorem norm_power_eq_line_integral (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hne : χ ≠ 1) (j : ℕ) (hj : 1 ≤ j) (t c : ℝ) (hc : 0 < c) :
    (‖χ.LFunction (centralPoint t)‖ ^ (2 * j) : ℝ) =
      VerticalContour.verticalIntegral (fun z => kernel χ j t z / z) c / (Real.pi : ℂ) := by
  have h := VerticalResidue.vertical_residue_formula (kernel χ j t)
    (differentiable_kernel χ hne j t) c hc
    (integrable_kernel_div_vertical χ hχ hne j hj t c hc.ne')
    (by simpa only [Complex.ofReal_neg] using
      integrable_kernel_div_vertical χ hχ hne j hj t (-c) (neg_ne_zero.mpr hc.ne'))
    ((kernel_horizontal_tendsto χ hχ hne j hj t c hc).mono_left atTop_le_cocompact)
    ((kernel_horizontal_tendsto χ hχ hne j hj t c hc).mono_left atBot_le_cocompact)
  rw [kernel_zero, negative_line_reflection χ hχ] at h
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  apply (eq_div_iff hpi).mpr
  linear_combination -h / 2

end DirichletWeylBound.EisensteinProductKernel
