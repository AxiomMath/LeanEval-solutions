module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselKOrderDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.SpectralTestMoments

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.MinusBesselTransform

open Complex MeasureTheory Filter Set
open scoped Topology

/-- The integrand in Annals (2.14), with the conventional K function. -/
noncomputable def integrand (h : ℝ → ℂ) (x t : ℝ) : ℂ :=
  BesselK.K (I * (2 * t : ℝ)) x * (Real.sinh (Real.pi * t) : ℂ) * (t : ℂ) * h t

/-- The minus Bessel transform, normalized as in Annals (2.14). -/
noncomputable def transform (h : ℝ → ℂ) (x : ℝ) : ℂ :=
  (4 / Real.pi : ℝ) * ∫ t in Ioi (0 : ℝ), integrand h x t

noncomputable def moment (h : ℝ → ℂ) : ℝ :=
  ∫ t : ℝ, ‖h t‖ * (1 + |t|) ^ (3 / 2 : ℝ)

noncomputable def kernelConstant : ℝ :=
  Real.exp 1 * Real.sqrt Real.pi * (2 : ℝ) ^ (1 / 2 : ℝ)

noncomputable def boundConstant : ℝ := 4 / Real.pi * kernelConstant

lemma kernelConstant_pos : 0 < kernelConstant := by
  unfold kernelConstant
  positivity

lemma boundConstant_pos : 0 < boundConstant := by
  unfold boundConstant
  exact mul_pos (by positivity) kernelConstant_pos

lemma sinh_le_exp (u : ℝ) : Real.sinh u ≤ Real.exp u := by
  rw [Real.sinh_eq]
  linarith [Real.exp_pos u, Real.exp_pos (-u)]

lemma norm_integrand_le (h : ℝ → ℂ) {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    ‖integrand h x t‖ ≤ kernelConstant * x ^ (-(1 / 2 : ℝ)) *
      (‖h t‖ * (1 + |t|) ^ (3 / 2 : ℝ)) := by
  have hK := BesselKOrderDecay.norm_K_imaginary_le (2 * t) hx
  have habs : |2 * t| = 2 * t := abs_of_nonneg (by positivity)
  have hH : 0 < 1 + |t| := by positivity
  have hp : (1 + |2 * t|) ^ (1 / 2 : ℝ) ≤
      (2 : ℝ) ^ (1 / 2 : ℝ) * (1 + |t|) ^ (1 / 2 : ℝ) := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hH.le]
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    rw [habs, abs_of_nonneg ht]
    linarith
  have hs : 0 ≤ Real.sinh (Real.pi * t) := Real.sinh_nonneg_iff.mpr (by positivity)
  have he : Real.exp (-Real.pi * |2 * t| / 2) * Real.exp (Real.pi * t) = 1 := by
    rw [← Real.exp_add, habs]
    rw [show -Real.pi * (2 * t) / 2 + Real.pi * t = 0 by ring, Real.exp_zero]
  have hpower : (1 + |t|) ^ (1 / 2 : ℝ) * (1 + |t|) =
      (1 + |t|) ^ (3 / 2 : ℝ) := by
    calc
      _ = (1 + |t|) ^ (1 / 2 : ℝ) * (1 + |t|) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hH]; norm_num
  rw [integrand, norm_mul, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hs, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
  calc
    _ ≤ (Real.exp 1 * Real.sqrt Real.pi * x ^ (-(1 / 2 : ℝ)) *
        (1 + |2 * t|) ^ (1 / 2 : ℝ) * Real.exp (-Real.pi * |2 * t| / 2)) *
        Real.exp (Real.pi * t) * (1 + |t|) * ‖h t‖ := by
      gcongr
      · exact sinh_le_exp _
      · exact (le_abs_self t).trans (by linarith)
    _ = (Real.exp 1 * Real.sqrt Real.pi * x ^ (-(1 / 2 : ℝ))) *
        (1 + |2 * t|) ^ (1 / 2 : ℝ) * (1 + |t|) * ‖h t‖ := by
      calc
        _ = (Real.exp 1 * Real.sqrt Real.pi * x ^ (-(1 / 2 : ℝ))) *
          (1 + |2 * t|) ^ (1 / 2 : ℝ) * (1 + |t|) * ‖h t‖ *
          (Real.exp (-Real.pi * |2 * t| / 2) * Real.exp (Real.pi * t)) := by ring
        _ = _ := by rw [he, mul_one]
    _ ≤ (Real.exp 1 * Real.sqrt Real.pi * x ^ (-(1 / 2 : ℝ))) *
        ((2 : ℝ) ^ (1 / 2 : ℝ) * (1 + |t|) ^ (1 / 2 : ℝ)) *
        (1 + |t|) * ‖h t‖ := by gcongr
    _ = _ := by
      simp only [abs_of_nonneg ht] at hpower ⊢
      unfold kernelConstant
      rw [← hpower]
      ring

lemma continuous_integrand (h : ℝ → ℂ) (hh : Continuous h) {x : ℝ} (hx : 0 < x) :
    Continuous (integrand h x) := by
  have hK : Continuous (fun t : ℝ => BesselK.K (I * (2 * t : ℝ)) x) :=
    (BesselK.differentiable_K_order hx).continuous.comp (by fun_prop)
  exact ((hK.mul (Complex.continuous_ofReal.comp (Real.continuous_sinh.comp
    (continuous_const.mul continuous_id)))).mul Complex.continuous_ofReal).mul hh

/-- Absolute convergence follows from the weighted L1 condition. -/
theorem integrable_integrand (h : ℝ → ℂ) (hh : Continuous h)
    (hm : Integrable (fun t : ℝ => ‖h t‖ * (1 + |t|) ^ (3 / 2 : ℝ)))
    {x : ℝ} (hx : 0 < x) : IntegrableOn (integrand h x) (Ioi 0) := by
  apply (hm.restrict.const_mul (kernelConstant * x ^ (-(1 / 2 : ℝ)))).mono'
    (continuous_integrand h hh hx).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact norm_integrand_le h hx ht.le

lemma moment_nonneg (h : ℝ → ℂ) : 0 ≤ moment h :=
  integral_nonneg fun t => mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by positivity) _)

/-- A uniform estimate with an explicit absolute constant. -/
theorem norm_transform_le (h : ℝ → ℂ)
    (hm : Integrable (fun t : ℝ => ‖h t‖ * (1 + |t|) ^ (3 / 2 : ℝ)))
    {x : ℝ} (hx : 0 < x) :
    ‖transform h x‖ ≤ boundConstant * x ^ (-(1 / 2 : ℝ)) * moment h := by
  have hb := norm_integral_le_of_norm_le
    (hm.restrict.const_mul (kernelConstant * x ^ (-(1 / 2 : ℝ))))
    (show ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ‖integrand h x t‖ ≤
      kernelConstant * x ^ (-(1 / 2 : ℝ)) * (‖h t‖ * (1 + |t|) ^ (3 / 2 : ℝ)) from by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact norm_integrand_le h hx ht.le)
  rw [integral_const_mul] at hb
  have hs : (∫ t in Ioi (0 : ℝ), ‖h t‖ * (1 + |t|) ^ (3 / 2 : ℝ)) ≤ moment h := by
    apply setIntegral_le_integral hm
    exact Eventually.of_forall fun t => mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by positivity) _)
  rw [transform, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (show 0 < 4 / Real.pi by positivity)]
  calc
    _ ≤ 4 / Real.pi * (kernelConstant * x ^ (-(1 / 2 : ℝ)) * moment h) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact hb.trans (mul_le_mul_of_nonneg_left hs (mul_nonneg kernelConstant_pos.le
        (Real.rpow_nonneg hx.le _)))
    _ = _ := by unfold boundConstant; ring

lemma integrand_im (h : ℝ → ℂ) (hh : ∀ t, (h t).im = 0) (x t : ℝ) :
    (integrand h x t).im = 0 := by
  simp only [integrand, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, BesselK.K_imaginary_order_im, hh, mul_zero, zero_mul, add_zero]

/-- The transform takes real values on real spectral tests. -/
theorem transform_im (h : ℝ → ℂ) (hh : Continuous h)
    (hm : Integrable (fun t : ℝ => ‖h t‖ * (1 + |t|) ^ (3 / 2 : ℝ)))
    (hr : ∀ t, (h t).im = 0) {x : ℝ} (hx : 0 < x) :
    (transform h x).im = 0 := by
  have hi := integral_im (integrable_integrand h hh hm hx)
  change (∫ t in Ioi (0 : ℝ), (integrand h x t).im) =
    (∫ t in Ioi (0 : ℝ), integrand h x t).im at hi
  simp only [integrand_im h hr, integral_zero] at hi
  simp [transform, Complex.mul_im, ← hi]

lemma continuousAt_integrand_x (h : ℝ → ℂ) {x : ℝ} (hx : 0 < x) (t : ℝ) :
    ContinuousAt (fun y => integrand h y t) x := by
  exact (((BesselK.hasDerivAt_K_x (I * (2 * t : ℝ)) hx).continuousAt.mul
    continuousAt_const).mul continuousAt_const).mul continuousAt_const

/-- Continuity is proved by an integrable bound uniform near every positive x. -/
theorem continuousAt_transform (h : ℝ → ℂ) (hh : Continuous h)
    (hm : Integrable (fun t : ℝ => ‖h t‖ * (1 + |t|) ^ (3 / 2 : ℝ)))
    {x : ℝ} (hx : 0 < x) : ContinuousAt (transform h) x := by
  have ha : 0 < x / 2 := by positivity
  have hn : ∀ᶠ y in 𝓝 x, x / 2 < y := Ioi_mem_nhds (by linarith)
  have hc : ContinuousAt (fun y => ∫ t in Ioi (0 : ℝ), integrand h y t) x := by
    apply continuousAt_of_dominated
      (bound := fun t => kernelConstant * (x / 2) ^ (-(1 / 2 : ℝ)) *
        (‖h t‖ * (1 + |t|) ^ (3 / 2 : ℝ)))
    · filter_upwards [hn] with y hy
      exact (continuous_integrand h hh (ha.trans hy)).aestronglyMeasurable
    · filter_upwards [hn] with y hy
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (norm_integrand_le h (ha.trans hy) ht.le).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos ha hy.le (by norm_num)) kernelConstant_pos.le)
          (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by positivity) _)))
    · exact hm.restrict.const_mul _
    · exact Eventually.of_forall (continuousAt_integrand_x h hx)
  exact continuousAt_const.mul hc

theorem continuousOn_transform (h : ℝ → ℂ) (hh : Continuous h)
    (hm : Integrable (fun t : ℝ => ‖h t‖ * (1 + |t|) ^ (3 / 2 : ℝ))) :
    ContinuousOn (transform h) (Ioi 0) :=
  fun _ hx => (continuousAt_transform h hh hm hx).continuousWithinAt

lemma continuous_lowTest_real (T : ℝ) :
    Continuous (fun t : ℝ => SpectralTest.lowTest T (t : ℂ)) :=
  (SpectralTest.differentiable_lowTest T).continuous.comp Complex.continuous_ofReal

/-- The actual low Gaussian test yields T^(5/2), uniformly for T≥1. -/
theorem exists_low_bound : ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
    (∀ x : ℝ, 0 < x → IntegrableOn
      (integrand (fun t => SpectralTest.lowTest T (t : ℂ)) x) (Ioi 0)) ∧
    ContinuousOn (transform (fun t => SpectralTest.lowTest T (t : ℂ))) (Ioi 0) ∧
    (∀ x : ℝ, 0 < x → (transform (fun t => SpectralTest.lowTest T (t : ℂ)) x).im = 0) ∧
    ∀ x : ℝ, 0 < x → ‖transform (fun t => SpectralTest.lowTest T (t : ℂ)) x‖ ≤
      C * x ^ (-(1 / 2 : ℝ)) * T ^ (5 / 2 : ℝ) := by
  obtain ⟨C, hC, hM⟩ := SpectralTestMoments.exists_low_moment_bound
  refine ⟨boundConstant * C, mul_pos boundConstant_pos hC, ?_⟩
  intro T hT
  obtain ⟨hm, hb⟩ := hM T (3 / 2) hT (by norm_num) (by norm_num)
  have hh := continuous_lowTest_real T
  refine ⟨fun x hx => integrable_integrand _ hh hm hx,
    continuousOn_transform _ hh hm, ?_, ?_⟩
  · intro x hx
    apply transform_im _ hh hm _ hx
    intro t
    simp only [SpectralTest.lowTest_real, Complex.ofReal_im]
  · intro x hx
    calc
      _ ≤ boundConstant * x ^ (-(1 / 2 : ℝ)) *
          (C * T ^ (1 + 3 / 2 : ℝ)) :=
        (norm_transform_le _ hm hx).trans
          (mul_le_mul_of_nonneg_left hb (mul_nonneg boundConstant_pos.le
            (Real.rpow_nonneg hx.le _)))
      _ = _ := by norm_num; ring

/-- The actual paired-sech test has the uniform short-interval moment bound. -/
theorem exists_short_bound : ∃ C : ℝ, 0 < C ∧ ∀ T Δ : ℝ, 0 < Δ →
    (∀ x : ℝ, 0 < x → IntegrableOn
      (integrand (fun t => SpectralTest.shortTest T Δ (t : ℂ)) x) (Ioi 0)) ∧
    ContinuousOn (transform (fun t => SpectralTest.shortTest T Δ (t : ℂ))) (Ioi 0) ∧
    (∀ x : ℝ, 0 < x →
      (transform (fun t => SpectralTest.shortTest T Δ (t : ℂ)) x).im = 0) ∧
    ∀ x : ℝ, 0 < x → ‖transform (fun t => SpectralTest.shortTest T Δ (t : ℂ)) x‖ ≤
      C * x ^ (-(1 / 2 : ℝ)) * Δ * (1 + |T| + Δ) ^ (3 / 2 : ℝ) := by
  obtain ⟨C, hC, hM⟩ := SpectralTestMoments.exists_short_moment_bound
  refine ⟨boundConstant * C, mul_pos boundConstant_pos hC, ?_⟩
  intro T Δ hΔ
  obtain ⟨hm, hb⟩ := hM T Δ (3 / 2) hΔ (by norm_num) (by norm_num)
  have hh := SpectralTest.continuous_shortTest_real T Δ
  refine ⟨fun x hx => integrable_integrand _ hh hm hx,
    continuousOn_transform _ hh hm, ?_, ?_⟩
  · intro x hx
    apply transform_im _ hh hm _ hx
    intro t
    simp only [SpectralTest.shortTest_real, Complex.ofReal_im]
  · intro x hx
    calc
      _ ≤ boundConstant * x ^ (-(1 / 2 : ℝ)) *
          (C * Δ * (1 + |T| + Δ) ^ (3 / 2 : ℝ)) :=
        (norm_transform_le _ hm hx).trans
          (mul_le_mul_of_nonneg_left hb (mul_nonneg boundConstant_pos.le
            (Real.rpow_nonneg hx.le _)))
      _ = _ := by ring

end DirichletWeylBound.MinusBesselTransform
