module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselTransformSmooth

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.BesselMinusSmooth

open Complex MeasureTheory Set Filter Finset BesselTransformSmooth
open scoped Topology ContDiff

lemma norm_cos_le_cosh_im (z : ℂ) : ‖Complex.cos z‖ ≤ Real.cosh z.im := by
  rw [Complex.cos, norm_div]
  have h := norm_add_le (Complex.exp (z * I)) (Complex.exp (-z * I))
  simp only [Complex.norm_exp, Complex.mul_re, I_re, I_im, mul_zero, mul_one, zero_sub,
    Complex.neg_im, neg_neg] at h
  norm_num only [norm_ofNat]
  rw [Real.cosh_eq]
  linarith

lemma power_exp_bound (k : ℕ) {y z : ℝ} (hy : 0 < y) (hz : 0 ≤ z) :
    z ^ k * Real.exp (-y * z) ≤
      ((k.factorial : ℝ) * (2 / y) ^ k) * Real.exp (-(y / 2) * z) := by
  have hp := Real.pow_div_factorial_le_exp (y * z / 2) (by positivity) k
  have hf : 0 < (k.factorial : ℝ) := by positivity
  have hp' : (y * z / 2) ^ k ≤ (k.factorial : ℝ) * Real.exp (y * z / 2) := by
    nlinarith [(div_le_iff₀ hf).mp hp]
  have he : z ^ k = (2 / y) ^ k * (y * z / 2) ^ k := by
    rw [← mul_pow]
    congr 1
    field_simp
  calc
    _ ≤ ((2 / y) ^ k * ((k.factorial : ℝ) * Real.exp (y * z / 2))) * Real.exp (-y * z) := by
      rw [he]
      gcongr
    _ = ((k.factorial : ℝ) * (2 / y) ^ k) * (Real.exp (y * z / 2) * Real.exp (-y * z)) := by ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

noncomputable def shiftKernel (τ θ : ℝ) (k : ℕ) (x u : ℝ) : ℂ :=
  (-Complex.cos (((-θ : ℝ) : ℂ) + (u : ℂ) * I)) ^ k *
    BesselKOrderDecay.rotatedKernel τ x (((-θ : ℝ) : ℂ) + (u : ℂ) * I)

noncomputable def shiftJet (τ θ : ℝ) (k : ℕ) (x : ℝ) : ℂ :=
  (1 / 2 : ℂ) * ∫ u : ℝ, shiftKernel τ θ k x u

lemma norm_shiftKernel_le (τ θ : ℝ) (k : ℕ) (x u : ℝ) :
    ‖shiftKernel τ θ k x u‖ ≤
      Real.exp (-θ * τ) * (Real.cosh u ^ k * Real.exp (-(x * Real.cos θ) * Real.cosh u)) := by
  have hc := norm_cos_le_cosh_im (((-θ : ℝ) : ℂ) + (u : ℂ) * I)
  simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add] at hc
  rw [shiftKernel, norm_mul, norm_pow, norm_neg, BesselKOrderDecay.norm_rotatedKernel,
    Real.cos_neg]
  calc
    _ ≤ Real.cosh u ^ k * Real.exp (-x * Real.cos θ * Real.cosh u + τ * -θ) := by gcongr
    _ = _ := by
      rw [show -x * Real.cos θ * Real.cosh u + τ * -θ = -θ * τ + (-(x * Real.cos θ) * Real.cosh u) by ring, Real.exp_add]
      ring

lemma shiftKernel_majorant {a x θ : ℝ} (ha : 0 < a) (hx : a ≤ x) (hθ : 0 < Real.cos θ)
    (τ : ℝ) (k : ℕ) (u : ℝ) :
    ‖shiftKernel τ θ k x u‖ ≤
      (Real.exp (-θ * τ) * ((k.factorial : ℝ) * (2 / (a * Real.cos θ)) ^ k)) *
        Real.exp (-((a * Real.cos θ) / 2) * Real.cosh u) := by
  apply (norm_shiftKernel_le τ θ k x u).trans
  calc
    _ ≤ Real.exp (-θ * τ) * (Real.cosh u ^ k * Real.exp (-(a * Real.cos θ) * Real.cosh u)) := by
      gcongr
    _ ≤ Real.exp (-θ * τ) * (((k.factorial : ℝ) * (2 / (a * Real.cos θ)) ^ k) *
        Real.exp (-((a * Real.cos θ) / 2) * Real.cosh u)) :=
      mul_le_mul_of_nonneg_left (power_exp_bound k (mul_pos ha hθ) (Real.cosh_pos _).le) (Real.exp_pos _).le
    _ = _ := by ring

lemma integrable_shiftKernel (τ : ℝ) {θ x : ℝ} (hθ : 0 < Real.cos θ) (hx : 0 < x) (k : ℕ) :
    Integrable (shiftKernel τ θ k x) := by
  apply ((BesselKOrderDecay.integrable_zero_kernel (by positivity : 0 < x * Real.cos θ / 2)).const_mul _).mono'
  · unfold shiftKernel BesselKOrderDecay.rotatedKernel
    exact (by fun_prop : Continuous (fun u : ℝ => _)).aestronglyMeasurable
  · exact Eventually.of_forall (shiftKernel_majorant hx le_rfl hθ τ k)

lemma hasDerivAt_shiftKernel (τ θ : ℝ) (k : ℕ) (x u : ℝ) :
    HasDerivAt (fun y : ℝ => shiftKernel τ θ k y u) (shiftKernel τ θ (k + 1) x u) x := by
  let w : ℂ := ((-θ : ℝ) : ℂ) + (u : ℂ) * I
  have h := (((hasDerivAt_id x).ofReal_comp.neg.mul_const (Complex.cos w)).add_const ((τ : ℂ) * w)).cexp
  have h2 : HasDerivAt (fun y : ℝ => shiftKernel τ θ k y u) _ x := h.const_mul ((-Complex.cos w) ^ k)
  refine h2.congr_deriv ?_
  simp only [shiftKernel, BesselKOrderDecay.rotatedKernel, w, Pi.neg_apply, id_eq,
    Complex.ofReal_one]
  ring

lemma hasDerivAt_shiftJet (τ : ℝ) {θ : ℝ} (hθ : 0 < Real.cos θ) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (shiftJet τ θ k) (shiftJet τ θ (k + 1) x) x := by
  have hn : Ioi (x / 2) ∈ 𝓝 x := Ioi_mem_nhds (by linarith)
  have hm : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (shiftKernel τ θ k y) volume := by
    filter_upwards [hn] with y hy
    exact (integrable_shiftKernel τ hθ (lt_trans (by positivity) hy) k).aestronglyMeasurable
  have hm' := (integrable_shiftKernel τ hθ hx (k + 1)).aestronglyMeasurable
  have hb : ∀ᵐ u : ℝ, ∀ y ∈ Ioi (x / 2), ‖shiftKernel τ θ (k + 1) y u‖ ≤
      (Real.exp (-θ * τ) * (((k + 1).factorial : ℝ) * (2 / ((x / 2) * Real.cos θ)) ^ (k + 1))) *
        Real.exp (-(((x / 2) * Real.cos θ) / 2) * Real.cosh u) :=
    Eventually.of_forall fun u y hy => shiftKernel_majorant (by positivity) hy.le hθ τ (k + 1) u
  have ht := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hn hm
    (integrable_shiftKernel τ hθ hx k) hm' hb
    ((BesselKOrderDecay.integrable_zero_kernel (by positivity : 0 < (x / 2) * Real.cos θ / 2)).const_mul _)
    (Eventually.of_forall fun u y _ => hasDerivAt_shiftKernel τ θ k y u)).2
  exact ht.const_mul (1 / 2 : ℂ)

lemma shiftJet_zero_eq_K {τ θ x : ℝ} (hτ : 0 ≤ τ) (hθ : 0 ≤ θ) (hθ' : θ < Real.pi / 2) (hx : 0 < x) :
    shiftJet τ θ 0 x = BesselK.K (I * (τ : ℂ)) x := by
  rw [BesselKOrderDecay.K_eq_shifted_line hτ hx hθ hθ']
  simp only [shiftJet, shiftKernel, pow_zero, one_mul, VerticalContour.verticalIntegral]

lemma iteratedDeriv_K_eq_shiftJet {τ θ x : ℝ} (hτ : 0 ≤ τ) (hθ : 0 ≤ θ) (hθ' : θ < Real.pi / 2)
    (k : ℕ) (hx : 0 < x) : iteratedDeriv k (BesselK.K (I * (τ : ℂ))) x = shiftJet τ θ k x := by
  have he : BesselK.K (I * (τ : ℂ)) =ᶠ[𝓝 x] shiftJet τ θ 0 := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (shiftJet_zero_eq_K hτ hθ hθ' hy).symm
  rw [he.iteratedDeriv_eq]
  exact iteratedDeriv_sequence (shiftJet τ θ) (fun k x hx => hasDerivAt_shiftJet τ
    (BesselKOrderDecay.cos_pos hθ hθ') k hx) k hx

lemma norm_shiftJet_le (τ : ℝ) (k : ℕ) {a x θ : ℝ} (ha : 0 < a) (hx : a ≤ x) (hθ : 0 < Real.cos θ) :
    ‖shiftJet τ θ k x‖ ≤ Real.exp (-θ * τ) * ((k.factorial : ℝ) * (2 / (a * Real.cos θ)) ^ k) *
      BesselKOrderDecay.zeroOrder (a * Real.cos θ / 2) := by
  rw [shiftJet, norm_mul]
  norm_num only [norm_div, norm_one, norm_ofNat]
  have hb := norm_integral_le_of_norm_le
    ((BesselKOrderDecay.integrable_zero_kernel (by positivity : 0 < a * Real.cos θ / 2)).const_mul
      (Real.exp (-θ * τ) * ((k.factorial : ℝ) * (2 / (a * Real.cos θ)) ^ k)))
    (Eventually.of_forall (shiftKernel_majorant ha hx hθ τ k))
  rw [integral_const_mul] at hb
  have hh := mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 1 / 2)
  unfold BesselKOrderDecay.zeroOrder
  nlinarith

noncomputable def kDerivativeConstant (a : ℝ) (k : ℕ) : ℝ :=
  Real.exp 1 * (k.factorial : ℝ) * (4 / a) ^ k * (1 + 2 * Real.pi / a)

lemma kDerivativeConstant_pos {a : ℝ} (ha : 0 < a) (k : ℕ) : 0 < kDerivativeConstant a k := by
  unfold kDerivativeConstant
  positivity

/-- All actual K derivatives retain exponential imaginary-order decay, with polynomial loss. -/
theorem norm_iteratedDeriv_K_imaginary_le {τ : ℝ} (hτ : 0 ≤ τ) (k : ℕ)
    {a x : ℝ} (ha : 0 < a) (hx : a ≤ x) :
    ‖iteratedDeriv k (BesselK.K (I * (τ : ℂ))) x‖ ≤
      kDerivativeConstant a k * (1 + τ) ^ (k + 1) * Real.exp (-Real.pi * τ / 2) := by
  let θ : ℝ := BesselKOrderDecay.shiftAngle τ
  have hθ := BesselKOrderDecay.shiftAngle_bounds τ
  have hc : 0 < Real.cos θ := BesselKOrderDecay.cos_pos hθ.1 hθ.2
  have hcl : 1 / (2 * (1 + τ)) ≤ Real.cos θ := by
    simpa only [abs_of_nonneg hτ] using BesselKOrderDecay.cos_shiftAngle_lower τ
  have hY : a / (2 * (1 + τ)) ≤ a * Real.cos θ := by
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hcl ha.le
  have hpow : 2 / (a * Real.cos θ) ≤ (4 / a) * (1 + τ) := by
    calc
      _ ≤ 2 / (a / (2 * (1 + τ))) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hY
      _ = _ := by field_simp; ring
  have hpi : Real.pi / (a * Real.cos θ) ≤ (2 * Real.pi / a) * (1 + τ) := by
    calc
      _ ≤ Real.pi / (a / (2 * (1 + τ))) := div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hY
      _ = _ := by field_simp
  have hz : BesselKOrderDecay.zeroOrder (a * Real.cos θ / 2) ≤ (1 + 2 * Real.pi / a) * (1 + τ) := by
    have h := BesselKOrderDecay.zeroOrder_le_sqrt (by positivity : 0 < a * Real.cos θ / 2)
    have he : 2 * (a * Real.cos θ / 2) = a * Real.cos θ := by ring
    rw [he] at h
    have hs : Real.sqrt (Real.pi / (a * Real.cos θ)) ≤ 1 + Real.pi / (a * Real.cos θ) := by
      have hp : 0 ≤ Real.pi / (a * Real.cos θ) := by positivity
      nlinarith [Real.sq_sqrt hp, sq_nonneg (Real.pi / (a * Real.cos θ)), Real.sqrt_nonneg (Real.pi / (a * Real.cos θ))]
    nlinarith [h.trans hs]
  have he : Real.exp (-θ * τ) ≤ Real.exp 1 * Real.exp (-Real.pi * τ / 2) := by
    simpa only [abs_of_nonneg hτ] using BesselKOrderDecay.exp_shiftAngle_le τ
  have hz0 := BesselKOrderDecay.zeroOrder_nonneg (a * Real.cos θ / 2)
  rw [iteratedDeriv_K_eq_shiftJet hτ hθ.1 hθ.2 k (ha.trans_le hx)]
  calc
    _ ≤ Real.exp (-θ * τ) * ((k.factorial : ℝ) * (2 / (a * Real.cos θ)) ^ k) *
        BesselKOrderDecay.zeroOrder (a * Real.cos θ / 2) := norm_shiftJet_le τ k ha hx hc
    _ ≤ (Real.exp 1 * Real.exp (-Real.pi * τ / 2)) *
        ((k.factorial : ℝ) * ((4 / a) * (1 + τ)) ^ k) * ((1 + 2 * Real.pi / a) * (1 + τ)) := by
      gcongr
    _ = _ := by rw [mul_pow, pow_succ]; unfold kDerivativeConstant; ring

lemma shiftJet_zero_angle (τ : ℝ) : shiftJet τ 0 0 = BesselK.K (I * (τ : ℂ)) := by
  funext x
  simp only [shiftJet, shiftKernel, pow_zero, one_mul, neg_zero, Complex.ofReal_zero,
    BesselKOrderDecay.rotatedKernel_zero, BesselK.K]

lemma iteratedDeriv_K_eq_zeroJet (τ : ℝ) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv k (BesselK.K (I * (τ : ℂ))) x = shiftJet τ 0 k x := by
  rw [← shiftJet_zero_angle]
  exact iteratedDeriv_sequence (shiftJet τ 0) (fun k x hx => hasDerivAt_shiftJet τ (by norm_num) k hx) k hx

/-- A simpler uniform-in-order bound is useful when a Gaussian already controls the spectral factor. -/
theorem norm_iteratedDeriv_K_imaginary_uniform (τ : ℝ) (k : ℕ) {a x : ℝ} (ha : 0 < a) (hx : a ≤ x) :
    ‖iteratedDeriv k (BesselK.K (I * (τ : ℂ))) x‖ ≤
      ((k.factorial : ℝ) * (2 / a) ^ k) * BesselKOrderDecay.zeroOrder (a / 2) := by
  rw [iteratedDeriv_K_eq_zeroJet τ k (ha.trans_le hx)]
  simpa only [neg_zero, zero_mul, Real.exp_zero, Real.cos_zero, mul_one, one_mul] using
    norm_shiftJet_le τ k ha hx (θ := 0) (by norm_num)

theorem norm_iteratedDeriv_K_imaginary_abs_le (τ : ℝ) (k : ℕ) {a x : ℝ} (ha : 0 < a) (hx : a ≤ x) :
    ‖iteratedDeriv k (BesselK.K (I * (τ : ℂ))) x‖ ≤
      kDerivativeConstant a k * (1 + |τ|) ^ (k + 1) * Real.exp (-Real.pi * |τ| / 2) := by
  rcases le_total 0 τ with hτ | hτ
  · simpa only [abs_of_nonneg hτ] using norm_iteratedDeriv_K_imaginary_le hτ k ha hx
  · have he : BesselK.K (I * ((-τ : ℝ) : ℂ)) = BesselK.K (I * (τ : ℂ)) := by
      funext y
      rw [show I * ((-τ : ℝ) : ℂ) = -(I * (τ : ℂ)) by push_cast; ring, BesselK.K_neg_order]
    have h := norm_iteratedDeriv_K_imaginary_le (neg_nonneg.mpr hτ) k ha hx
    simpa only [he, abs_of_nonpos hτ] using h

lemma continuous_zeroJet (k : ℕ) {x : ℝ} (hx : 0 < x) : Continuous (fun τ : ℝ => shiftJet τ 0 k x) := by
  apply Continuous.const_mul
  apply continuous_of_dominated (bound := fun u : ℝ =>
    ((k.factorial : ℝ) * (2 / x) ^ k) * Real.exp (-(x / 2) * Real.cosh u))
  · intro τ
    exact (integrable_shiftKernel τ (θ := 0) (by norm_num) hx k).aestronglyMeasurable
  · intro τ
    apply Eventually.of_forall
    intro u
    simpa only [neg_zero, zero_mul, Real.exp_zero, Real.cos_zero, mul_one, one_mul]
      using shiftKernel_majorant hx le_rfl (θ := 0) (by norm_num) τ k u
  · exact (BesselKOrderDecay.integrable_zero_kernel (by positivity : 0 < x / 2)).const_mul _
  · exact Eventually.of_forall fun u => by unfold shiftKernel BesselKOrderDecay.rotatedKernel; fun_prop

lemma continuous_iteratedDeriv_K_imaginary (k : ℕ) {x : ℝ} (hx : 0 < x) :
    Continuous (fun τ : ℝ => iteratedDeriv k (BesselK.K (I * (τ : ℂ))) x) := by
  simp_rw [iteratedDeriv_K_eq_zeroJet _ k hx]
  exact continuous_zeroJet k hx

noncomputable def minusKernelJet (h : ℝ → ℂ) (k : ℕ) (x t : ℝ) : ℂ :=
  iteratedDeriv k (BesselK.K (I * ((2 * t : ℝ) : ℂ))) x *
    (Real.sinh (Real.pi * t) : ℂ) * (t : ℂ) * h t

noncomputable def minusJet (h : ℝ → ℂ) (k : ℕ) (x : ℝ) : ℂ :=
  (4 / Real.pi : ℝ) * ∫ t in Ioi (0 : ℝ), minusKernelJet h k x t

lemma norm_iteratedDeriv_K_mul_sinh_le {t : ℝ} (ht : 0 ≤ t) (k : ℕ) {a x : ℝ} (ha : 0 < a) (hx : a ≤ x) :
    ‖iteratedDeriv k (BesselK.K (I * ((2 * t : ℝ) : ℂ))) x * (Real.sinh (Real.pi * t) : ℂ)‖ ≤
      (2 ^ (k + 1) * kDerivativeConstant a k) * (1 + |t|) ^ (k + 1) := by
  have hC := (kDerivativeConstant_pos ha k).le
  have hs0 : 0 ≤ Real.sinh (Real.pi * t) := by positivity
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
  calc
    _ ≤ (kDerivativeConstant a k * (1 + 2 * t) ^ (k + 1) * Real.exp (-Real.pi * (2 * t) / 2)) *
        Real.exp (Real.pi * t) :=
      mul_le_mul (norm_iteratedDeriv_K_imaginary_le (by positivity) k ha hx)
        (MinusBesselTransform.sinh_le_exp _) hs0 (by positivity)
    _ = kDerivativeConstant a k * (1 + 2 * t) ^ (k + 1) := by
      rw [mul_assoc, ← Real.exp_add, show -Real.pi * (2 * t) / 2 + Real.pi * t = 0 by ring,
        Real.exp_zero, mul_one]
    _ ≤ kDerivativeConstant a k * (2 * (1 + |t|)) ^ (k + 1) := by
      gcongr
      rw [abs_of_nonneg ht]
      linarith
    _ = _ := by rw [mul_pow]; ring

lemma norm_minusKernelJet_le (h : ℝ → ℂ) (k : ℕ) {a x : ℝ} (ha : 0 < a) (hx : a ≤ x)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖minusKernelJet h k x t‖ ≤
      (2 ^ (k + 1) * kDerivativeConstant a k) * (‖h t‖ * (1 + |t|) ^ (k + 2)) := by
  have hC := (kDerivativeConstant_pos ha k).le
  rw [minusKernelJet, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ ((2 ^ (k + 1) * kDerivativeConstant a k) * (1 + |t|) ^ (k + 1)) * (1 + |t|) * ‖h t‖ := by
      gcongr
      · exact norm_iteratedDeriv_K_mul_sinh_le ht k ha hx
      · linarith [abs_nonneg t]
    _ = _ := by rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]; ring

lemma continuous_minusKernelJet (h : ℝ → ℂ) (hh : Continuous h) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    Continuous (minusKernelJet h k x) :=
  ((((continuous_iteratedDeriv_K_imaginary k hx).comp (by fun_prop)).mul (by fun_prop)).mul
    Complex.continuous_ofReal).mul hh

lemma integrable_minusKernelJet (h : ℝ → ℂ) (hh : Continuous h) (hm : AllPolynomialMoments h)
    (k : ℕ) {x : ℝ} (hx : 0 < x) : IntegrableOn (minusKernelJet h k x) (Ioi 0) := by
  apply (((hm (k + 2)).const_mul (2 ^ (k + 1) * kDerivativeConstant x k)).integrableOn).mono'
    (continuous_minusKernelJet h hh k hx).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact norm_minusKernelJet_le h k hx le_rfl ht.le

lemma hasDerivAt_minusKernelJet (h : ℝ → ℂ) (k : ℕ) {x : ℝ} (hx : 0 < x) (t : ℝ) :
    HasDerivAt (fun y : ℝ => minusKernelJet h k y t) (minusKernelJet h (k + 1) x t) x := by
  exact (((hasDerivAt_iteratedDeriv (BesselSmooth.contDiffOn_K _) k hx).mul_const _).mul_const _).mul_const _

/-- All derivatives of the actual minus transform are justified by polynomial spectral moments. -/
theorem hasDerivAt_minusJet (h : ℝ → ℂ) (hh : Continuous h) (hm : AllPolynomialMoments h)
    (k : ℕ) {x : ℝ} (hx : 0 < x) : HasDerivAt (minusJet h k) (minusJet h (k + 1) x) x := by
  have hn : Ioi (x / 2) ∈ 𝓝 x := Ioi_mem_nhds (by linarith)
  have hmeas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (minusKernelJet h k y) (volume.restrict (Ioi 0)) := by
    filter_upwards [hn] with y hy
    exact (continuous_minusKernelJet h hh k (lt_trans (by positivity : 0 < x / 2) hy)).aestronglyMeasurable
  have hb : ∀ᵐ (t : ℝ) ∂volume.restrict (Ioi 0), ∀ y ∈ Ioi (x / 2), ‖minusKernelJet h (k + 1) y t‖ ≤
      (2 ^ ((k + 1) + 1) * kDerivativeConstant (x / 2) (k + 1)) *
        (‖h t‖ * (1 + |t|) ^ ((k + 1) + 2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact fun y hy => norm_minusKernelJet_le h (k + 1) (by positivity) hy.le ht.le
  have hd : ∀ᵐ (t : ℝ) ∂volume.restrict (Ioi 0), ∀ y ∈ Ioi (x / 2),
      HasDerivAt (fun y : ℝ => minusKernelJet h k y t) (minusKernelJet h (k + 1) y t) y :=
    Eventually.of_forall fun t y hy => hasDerivAt_minusKernelJet h k (lt_trans (by positivity) hy) t
  have ht := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hn hmeas
    (integrable_minusKernelJet h hh hm k hx)
    (continuous_minusKernelJet h hh (k + 1) hx).aestronglyMeasurable hb
    (((hm ((k + 1) + 2)).const_mul _).integrableOn) hd).2
  exact ht.const_mul ((4 / Real.pi : ℝ) : ℂ)

theorem contDiffOn_minus_transform (h : ℝ → ℂ) (hh : Continuous h) (hm : AllPolynomialMoments h) :
    ContDiffOn ℝ ∞ (MinusBesselTransform.transform h) (Ioi 0) := by
  have he : minusJet h 0 = MinusBesselTransform.transform h := by
    funext x
    simp only [minusJet, minusKernelJet, iteratedDeriv_zero, MinusBesselTransform.transform,
      MinusBesselTransform.integrand]
  rw [← he, contDiffOn_infty]
  intro n
  exact contDiffOn_sequence (minusJet h) (fun k x hx => hasDerivAt_minusJet h hh hm k hx) n 0

theorem contDiffOn_minus_lowTest {T : ℝ} (hT : 1 ≤ T) :
    ContDiffOn ℝ ∞ (MinusBesselTransform.transform (fun t : ℝ => SpectralTest.lowTest T (t : ℂ))) (Ioi 0) :=
  contDiffOn_minus_transform _ (MinusBesselTransform.continuous_lowTest_real T) (lowTest_allPolynomialMoments hT)

theorem contDiffOn_minus_shortTest (T : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    ContDiffOn ℝ ∞ (MinusBesselTransform.transform (fun t : ℝ => SpectralTest.shortTest T Δ (t : ℂ))) (Ioi 0) :=
  contDiffOn_minus_transform _ (SpectralTest.continuous_shortTest_real T Δ) (shortTest_allPolynomialMoments T hΔ)

/-- Both genuine low-test Bessel transforms are smooth on the positive half-line. -/
theorem contDiffOn_lowTest_transforms {T : ℝ} (hT : 1 ≤ T) :
    ContDiffOn ℝ ∞ (PlusBesselTransform.transform (fun t : ℝ => SpectralTest.lowTest T (t : ℂ))) (Ioi 0) ∧
    ContDiffOn ℝ ∞ (MinusBesselTransform.transform (fun t : ℝ => SpectralTest.lowTest T (t : ℂ))) (Ioi 0) :=
  ⟨contDiffOn_plus_lowTest hT, contDiffOn_minus_lowTest hT⟩

/-- Both genuine short-test Bessel transforms are smooth for every positive width. -/
theorem contDiffOn_shortTest_transforms (T : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    ContDiffOn ℝ ∞ (PlusBesselTransform.transform (fun t : ℝ => SpectralTest.shortTest T Δ (t : ℂ))) (Ioi 0) ∧
    ContDiffOn ℝ ∞ (MinusBesselTransform.transform (fun t : ℝ => SpectralTest.shortTest T Δ (t : ℂ))) (Ioi 0) :=
  ⟨contDiffOn_plus_shortTest T hΔ, contDiffOn_minus_shortTest T hΔ⟩

end DirichletWeylBound.BesselMinusSmooth
