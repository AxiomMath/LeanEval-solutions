module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselMinusSmooth

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.LowMinusDecay

open Complex MeasureTheory Set Filter BesselMinusSmooth BesselTransformSmooth
open scoped Topology ContDiff

/-- The shifted all-order K estimate retains exponential decay in x/order. -/
theorem norm_iteratedDeriv_K_imaginary_exp_le {τ : ℝ} (hτ : 0 ≤ τ) (k : ℕ)
    {x : ℝ} (hx : 0 < x) :
    ‖iteratedDeriv k (BesselK.K (I * (τ : ℂ))) x‖ ≤
      kDerivativeConstant x k * (1 + τ) ^ (k + 1) * Real.exp (-Real.pi * τ / 2) * Real.exp (-x / (4 * (1 + τ))) := by
  let a : ℝ := x
  have ha : 0 < a := hx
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
  have hz : BesselKOrderDecay.zeroOrder (a * Real.cos θ / 2) ≤
      ((1 + 2 * Real.pi / a) * (1 + τ)) * Real.exp (-x / (4 * (1 + τ))) := by
    have h := BesselKOrderDecay.zeroOrder_le (by positivity : 0 < a * Real.cos θ / 2)
    have he : 2 * (a * Real.cos θ / 2) = a * Real.cos θ := by ring
    rw [he] at h
    have hs : Real.sqrt (Real.pi / (a * Real.cos θ)) ≤ 1 + Real.pi / (a * Real.cos θ) := by
      have hp : 0 ≤ Real.pi / (a * Real.cos θ) := by positivity
      nlinarith [Real.sq_sqrt hp, sq_nonneg (Real.pi / (a * Real.cos θ)), Real.sqrt_nonneg (Real.pi / (a * Real.cos θ))]
    have hs' : Real.sqrt (Real.pi / (a * Real.cos θ)) ≤ (1 + 2 * Real.pi / a) * (1 + τ) := by
      nlinarith
    have he' : Real.exp (-(a * Real.cos θ / 2)) ≤ Real.exp (-x / (4 * (1 + τ))) := by
      apply Real.exp_le_exp.mpr
      have hd : a / (2 * (1 + τ)) / 2 = x / (4 * (1 + τ)) := by dsimp [a]; field_simp; ring
      rw [neg_div]
      linarith
    exact h.trans (by nlinarith [mul_le_mul he' hs' (Real.sqrt_nonneg _) (Real.exp_pos _).le])
  have he : Real.exp (-θ * τ) ≤ Real.exp 1 * Real.exp (-Real.pi * τ / 2) := by
    simpa only [abs_of_nonneg hτ] using BesselKOrderDecay.exp_shiftAngle_le τ
  have hz0 := BesselKOrderDecay.zeroOrder_nonneg (a * Real.cos θ / 2)
  rw [iteratedDeriv_K_eq_shiftJet hτ hθ.1 hθ.2 k hx]
  calc
    _ ≤ Real.exp (-θ * τ) * ((k.factorial : ℝ) * (2 / (a * Real.cos θ)) ^ k) *
        BesselKOrderDecay.zeroOrder (a * Real.cos θ / 2) := norm_shiftJet_le τ k ha le_rfl hc
    _ ≤ (Real.exp 1 * Real.exp (-Real.pi * τ / 2)) *
        ((k.factorial : ℝ) * ((4 / a) * (1 + τ)) ^ k) * (((1 + 2 * Real.pi / a) * (1 + τ)) * Real.exp (-x / (4 * (1 + τ)))) := by
      gcongr
    _ = _ := by rw [mul_pow, pow_succ]; unfold kDerivativeConstant; dsimp [a]; ring

theorem norm_iteratedDeriv_K_imaginary_abs_exp_le (τ : ℝ) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    ‖iteratedDeriv k (BesselK.K (I * (τ : ℂ))) x‖ ≤
      kDerivativeConstant x k * (1 + |τ|) ^ (k + 1) * Real.exp (-Real.pi * |τ| / 2) *
        Real.exp (-x / (4 * (1 + |τ|))) := by
  rcases le_total 0 τ with hτ | hτ
  · simpa only [abs_of_nonneg hτ] using norm_iteratedDeriv_K_imaginary_exp_le hτ k hx
  · have he : BesselK.K (I * ((-τ : ℝ) : ℂ)) = BesselK.K (I * (τ : ℂ)) := by
      funext y
      rw [show I * ((-τ : ℝ) : ℂ) = -(I * (τ : ℂ)) by push_cast; ring, BesselK.K_neg_order]
    have h := norm_iteratedDeriv_K_imaginary_exp_le (neg_nonneg.mpr hτ) k hx
    simpa only [he, abs_of_nonpos hτ] using h

noncomputable def kernelDecayConstant (x : ℝ) : ℝ := 2 * Real.exp 1 * (1 + 2 * Real.pi / x)

lemma kernelDecayConstant_pos {x : ℝ} (hx : 0 < x) : 0 < kernelDecayConstant x := by
  unfold kernelDecayConstant
  positivity

lemma norm_minus_integrand_exp_le (h : ℝ → ℂ) {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    ‖MinusBesselTransform.integrand h x t‖ ≤ kernelDecayConstant x *
      (‖h t‖ * (1 + t) ^ 2) * Real.exp (-x / (8 * (1 + t))) := by
  have hK := norm_iteratedDeriv_K_imaginary_exp_le (show 0 ≤ 2 * t by positivity) 0 hx
  simp only [iteratedDeriv_zero, zero_add, pow_one, kDerivativeConstant, Nat.factorial_zero,
    Nat.cast_one, pow_zero, mul_one] at hK
  have hs0 : 0 ≤ Real.sinh (Real.pi * t) := by positivity
  have he : Real.exp (-x / (4 * (1 + 2 * t))) ≤ Real.exp (-x / (8 * (1 + t))) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div]
    apply neg_le_neg
    apply div_le_div_of_nonneg_left hx.le (by positivity)
    linarith
  rw [MinusBesselTransform.integrand, norm_mul, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
  calc
    _ ≤ (Real.exp 1 * (1 + 2 * Real.pi / x) * (1 + 2 * t) * Real.exp (-Real.pi * (2 * t) / 2) *
        Real.exp (-x / (4 * (1 + 2 * t)))) * Real.exp (Real.pi * t) * t * ‖h t‖ := by
      gcongr
      exact MinusBesselTransform.sinh_le_exp _
    _ = (Real.exp 1 * (1 + 2 * Real.pi / x) * (1 + 2 * t)) * t * ‖h t‖ *
        Real.exp (-x / (4 * (1 + 2 * t))) := by
      have hc : Real.exp (-Real.pi * (2 * t) / 2) * Real.exp (Real.pi * t) = 1 := by
        rw [← Real.exp_add, show -Real.pi * (2 * t) / 2 + Real.pi * t = 0 by ring, Real.exp_zero]
      calc
        _ = ((Real.exp 1 * (1 + 2 * Real.pi / x) * (1 + 2 * t)) * t * ‖h t‖ *
            Real.exp (-x / (4 * (1 + 2 * t)))) *
            (Real.exp (-Real.pi * (2 * t) / 2) * Real.exp (Real.pi * t)) := by ring
        _ = _ := by rw [hc, mul_one]
    _ ≤ (Real.exp 1 * (1 + 2 * Real.pi / x) * (2 * (1 + t))) * (1 + t) * ‖h t‖ *
        Real.exp (-x / (8 * (1 + t))) := by
      gcongr <;> linarith
    _ = _ := by unfold kernelDecayConstant; ring

lemma one_add_pow_mul_exp_neg_le (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (1 + r)^n * Real.exp (-r) ≤ (n.factorial : ℝ) * Real.exp 1 := by
  have hp := Real.pow_div_factorial_le_exp (1 + r) (by positivity) n
  have hf : 0 < (n.factorial : ℝ) := by positivity
  have hp' : (1 + r)^n ≤ (n.factorial : ℝ) * Real.exp (1 + r) := by
    nlinarith [(div_le_iff₀ hf).mp hp]
  calc
    _ ≤ ((n.factorial : ℝ) * Real.exp (1 + r)) * Real.exp (-r) := by gcongr
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

noncomputable def decayTradeConstant (n : ℕ) : ℝ := 8^n * (n.factorial : ℝ) * Real.exp 1

lemma decayTradeConstant_pos (n : ℕ) : 0 < decayTradeConstant n := by
  unfold decayTradeConstant
  positivity

lemma scaled_weight_exp_trade (n : ℕ) {T x t : ℝ} (hT : 1 ≤ T) (hx : 0 ≤ x) (ht : 0 ≤ t) :
    (1 + x / T)^n * Real.exp (-x / (8 * (1 + t))) ≤
      decayTradeConstant n * (1 + t / T)^n := by
  have hT0 : 0 < T := by linarith
  let r : ℝ := x / (8 * (1 + t))
  have hr : 0 ≤ r := by positivity
  have hv : (1 + t) / T ≤ 1 + t / T := by
    apply (div_le_iff₀ hT0).mpr
    rw [add_mul, one_mul, div_mul_cancel₀ _ hT0.ne']
    linarith
  have hh : x / T ≤ 8 * (1 + t / T) * r := by
    calc
      _ = 8 * r * ((1 + t) / T) := by dsimp [r]; field_simp
      _ ≤ 8 * r * (1 + t / T) := by gcongr
      _ = _ := by ring
  have hb : 1 + x / T ≤ (8 * (1 + t / T)) * (1 + r) := by
    have hv0 : 0 ≤ t / T := by positivity
    nlinarith
  rw [neg_div]
  change (1 + x / T)^n * Real.exp (-r) ≤ _
  calc
    _ ≤ ((8 * (1 + t / T)) * (1 + r))^n * Real.exp (-r) := by gcongr
    _ = (8^n * (1 + t / T)^n) * ((1 + r)^n * Real.exp (-r)) := by rw [mul_pow, mul_pow]; ring
    _ ≤ (8^n * (1 + t / T)^n) * ((n.factorial : ℝ) * Real.exp 1) := by
      exact mul_le_mul_of_nonneg_left (one_add_pow_mul_exp_neg_le n hr) (by positivity)
    _ = _ := by unfold decayTradeConstant; ring

noncomputable def scaledLowMomentIntegrand (T : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ‖SpectralTest.lowTest T (t : ℂ)‖ * (1 + |t|)^2 * (1 + |t| / T)^n

lemma integrable_scaledLowMomentIntegrand {T : ℝ} (hT : 1 ≤ T) (n : ℕ) :
    Integrable (scaledLowMomentIntegrand T n) := by
  have hT0 : 0 < T := by linarith
  apply (lowTest_allPolynomialMoments hT (n + 2)).mono' (by
    unfold scaledLowMomentIntegrand
    have hh := MinusBesselTransform.continuous_lowTest_real T
    exact (by fun_prop : Continuous (fun t : ℝ => _)).aestronglyMeasurable)
  apply Eventually.of_forall
  intro t
  rw [scaledLowMomentIntegrand, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hd : |t| / T ≤ |t| := (div_le_self (abs_nonneg t) hT)
  calc
    _ ≤ ‖SpectralTest.lowTest T (t : ℂ)‖ * (1 + |t|)^2 * (1 + |t|)^n := by gcongr
    _ = _ := by rw [pow_add]; ring

lemma integrable_gaussianProfile_height_pow (n : ℕ) :
    Integrable (fun v : ℝ => SpectralTestMoments.gaussianProfile v * (1 + |v|)^n) := by
  have h := lowTest_allPolynomialMoments (T := 1) le_rfl n
  simpa only [SpectralTest.norm_lowTest_real, SpectralTestMoments.gaussianProfile,
    div_one, one_pow] using h

noncomputable def lowMomentConstant (n : ℕ) : ℝ :=
  |∫ v : ℝ, SpectralTestMoments.gaussianProfile v * (1 + |v|)^(n + 2)| + 1

lemma lowMomentConstant_pos (n : ℕ) : 0 < lowMomentConstant n := by
  unfold lowMomentConstant
  positivity

lemma scaledLowMoment_dilate_le {T : ℝ} (hT : 1 ≤ T) (n : ℕ) (v : ℝ) :
    scaledLowMomentIntegrand T n (T * v) ≤
      T^2 * (SpectralTestMoments.gaussianProfile v * (1 + |v|)^(n + 2)) := by
  have hT0 : 0 < T := by linarith
  have hh := SpectralTestMoments.lowTest_le_gaussianProfile hT (T * v)
  rw [mul_div_cancel_left₀ _ hT0.ne'] at hh
  have hp0 : 0 ≤ SpectralTestMoments.gaussianProfile v := by unfold SpectralTestMoments.gaussianProfile; positivity
  have ha : |T * v| = T * |v| := by rw [abs_mul, abs_of_pos hT0]
  have hb : 1 + T * |v| ≤ T * (1 + |v|) := by nlinarith
  rw [scaledLowMomentIntegrand, ha, mul_div_cancel_left₀ _ hT0.ne']
  calc
    _ ≤ SpectralTestMoments.gaussianProfile v * (T * (1 + |v|))^2 * (1 + |v|)^n := by
      gcongr
    _ = _ := by rw [mul_pow, pow_add]; ring

/-- Uniform scaled moments of the actual low test, with exactly T³ growth. -/
theorem integral_scaledLowMoment_le {T : ℝ} (hT : 1 ≤ T) (n : ℕ) :
    (∫ t : ℝ, scaledLowMomentIntegrand T n t) ≤ lowMomentConstant n * T^3 := by
  have hT0 : 0 < T := by linarith
  have hi : Integrable (fun v : ℝ => scaledLowMomentIntegrand T n (T * v)) :=
    (integrable_scaledLowMomentIntegrand hT n).comp_mul_left' hT0.ne'
  rw [SpectralTestMoments.integral_affine (scaledLowMomentIntegrand T n) hT0 0]
  simp only [add_zero]
  have hm : (∫ v : ℝ, SpectralTestMoments.gaussianProfile v * (1 + |v|)^(n + 2)) ≤ lowMomentConstant n := by
    unfold lowMomentConstant
    linarith [le_abs_self (∫ v : ℝ, SpectralTestMoments.gaussianProfile v * (1 + |v|)^(n + 2))]
  calc
    _ ≤ T * ∫ v : ℝ, T^2 * (SpectralTestMoments.gaussianProfile v * (1 + |v|)^(n + 2)) := by
      apply mul_le_mul_of_nonneg_left _ hT0.le
      exact integral_mono hi ((integrable_gaussianProfile_height_pow (n + 2)).const_mul _) (scaledLowMoment_dilate_le hT n)
    _ = T * (T^2 * ∫ v : ℝ, SpectralTestMoments.gaussianProfile v * (1 + |v|)^(n + 2)) := by rw [integral_const_mul]
    _ ≤ T * (T^2 * lowMomentConstant n) := by gcongr
    _ = _ := by ring

lemma norm_low_integrand_decay_le (n : ℕ) {T x t : ℝ} (hT : 1 ≤ T) (hx : 0 < x) (ht : 0 ≤ t) :
    ‖MinusBesselTransform.integrand (fun u : ℝ => SpectralTest.lowTest T (u : ℂ)) x t‖ ≤
      (kernelDecayConstant x * decayTradeConstant n / (1 + x / T)^n) * scaledLowMomentIntegrand T n t := by
  have hT0 : 0 < T := by linarith
  have hw : 0 < (1 + x / T)^n := by positivity
  have he : Real.exp (-x / (8 * (1 + t))) ≤ decayTradeConstant n * (1 + t / T)^n / (1 + x / T)^n := by
    apply (le_div_iff₀ hw).mpr
    simpa only [mul_comm] using scaled_weight_exp_trade n hT hx.le ht
  calc
    _ ≤ kernelDecayConstant x * (‖SpectralTest.lowTest T (t : ℂ)‖ * (1 + t)^2) *
        Real.exp (-x / (8 * (1 + t))) := norm_minus_integrand_exp_le _ hx ht
    _ ≤ kernelDecayConstant x * (‖SpectralTest.lowTest T (t : ℂ)‖ * (1 + t)^2) *
        (decayTradeConstant n * (1 + t / T)^n / (1 + x / T)^n) := by
      exact mul_le_mul_of_nonneg_left he (mul_nonneg (kernelDecayConstant_pos hx).le (by positivity))
    _ = _ := by rw [scaledLowMomentIntegrand, abs_of_nonneg ht]; ring

noncomputable def lowDecayConstant (n : ℕ) : ℝ :=
  4 / Real.pi * decayTradeConstant n * lowMomentConstant n

lemma lowDecayConstant_pos (n : ℕ) : 0 < lowDecayConstant n := by
  unfold lowDecayConstant
  exact mul_pos (mul_pos (by positivity) (decayTradeConstant_pos n)) (lowMomentConstant_pos n)

/-- Arbitrary polynomial spatial decay of the actual low minus transform, with explicit small-x factor. -/
theorem norm_low_transform_decay_nat (n : ℕ) {T x : ℝ} (hT : 1 ≤ T) (hx : 0 < x) :
    ‖MinusBesselTransform.transform (fun t : ℝ => SpectralTest.lowTest T (t : ℂ)) x‖ ≤
      lowDecayConstant n * kernelDecayConstant x * T^3 / (1 + x / T)^n := by
  have hT0 : 0 < T := by linarith
  have hK := (kernelDecayConstant_pos hx).le
  have hD := (decayTradeConstant_pos n).le
  have hi := integrable_scaledLowMomentIntegrand hT n
  have hb := norm_integral_le_of_norm_le
    (hi.integrableOn.const_mul (kernelDecayConstant x * decayTradeConstant n / (1 + x / T)^n))
    (show ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      ‖MinusBesselTransform.integrand (fun u : ℝ => SpectralTest.lowTest T (u : ℂ)) x t‖ ≤
        (kernelDecayConstant x * decayTradeConstant n / (1 + x / T)^n) * scaledLowMomentIntegrand T n t from by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact norm_low_integrand_decay_le n hT hx ht.le)
  rw [integral_const_mul] at hb
  have hs : (∫ t in Ioi (0 : ℝ), scaledLowMomentIntegrand T n t) ≤ lowMomentConstant n * T^3 := by
    apply (setIntegral_le_integral hi _).trans (integral_scaledLowMoment_le hT n)
    exact Eventually.of_forall fun t => by unfold scaledLowMomentIntegrand; positivity
  rw [MinusBesselTransform.transform, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 4 / Real.pi)]
  calc
    _ ≤ 4 / Real.pi * ((kernelDecayConstant x * decayTradeConstant n / (1 + x / T)^n) *
        (lowMomentConstant n * T^3)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact hb.trans (mul_le_mul_of_nonneg_left hs (by positivity))
    _ = _ := by unfold lowDecayConstant; ring

lemma kernelDecayConstant_le_one {x : ℝ} (hx : 1 ≤ x) : kernelDecayConstant x ≤ kernelDecayConstant 1 := by
  unfold kernelDecayConstant
  gcongr

/-- Uniform rapid decay for x≥1; the power T³ is independent of the decay order. -/
theorem norm_low_transform_decay_nat_large (n : ℕ) {T x : ℝ} (hT : 1 ≤ T) (hx : 1 ≤ x) :
    ‖MinusBesselTransform.transform (fun t : ℝ => SpectralTest.lowTest T (t : ℂ)) x‖ ≤
      (lowDecayConstant n * kernelDecayConstant 1) * T^3 * (1 + x / T)^(-(n : ℝ)) := by
  have hx0 : 0 < x := by linarith
  have hT0 : 0 < T := by linarith
  have hC := (lowDecayConstant_pos n).le
  rw [Real.rpow_neg (by positivity : 0 ≤ 1 + x / T), Real.rpow_natCast, ← div_eq_mul_inv]
  exact (norm_low_transform_decay_nat n hT hx0).trans (by
    gcongr
    exact kernelDecayConstant_le_one hx)

/-- Every positive real spatial-decay order is available uniformly in T≥1. -/
theorem exists_low_minus_decay (A : ℝ) (_hA : 0 < A) : ∃ C : ℝ, 0 < C ∧ ∀ T x : ℝ,
    1 ≤ T → 1 ≤ x →
    ‖MinusBesselTransform.transform (fun t : ℝ => SpectralTest.lowTest T (t : ℂ)) x‖ ≤
      C * T^3 * (1 + x / T)^(-A) := by
  obtain ⟨n, hn⟩ := exists_nat_ge A
  refine ⟨lowDecayConstant n * kernelDecayConstant 1,
    mul_pos (lowDecayConstant_pos n) (kernelDecayConstant_pos (by norm_num)), ?_⟩
  intro T x hT hx
  have hT0 : 0 < T := by linarith
  have hx0 : 0 < x := by linarith
  apply (norm_low_transform_decay_nat_large n hT hx).trans
  apply mul_le_mul_of_nonneg_left _ (by
    exact mul_nonneg (mul_pos (lowDecayConstant_pos n) (kernelDecayConstant_pos (by norm_num))).le (by positivity))
  exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (div_nonneg hx0.le hT0.le)) (by linarith)

/-- Beyond T^(1+δ), the actual low minus transform is smaller than every prescribed power of T. -/
theorem exists_low_minus_negligible (δ M : ℝ) (hδ : 0 < δ) : ∃ C : ℝ, 0 < C ∧ ∀ T x : ℝ,
    1 ≤ T → T^(1 + δ) ≤ x →
    ‖MinusBesselTransform.transform (fun t : ℝ => SpectralTest.lowTest T (t : ℂ)) x‖ ≤ C * T^(-M) := by
  let A : ℝ := (|M| + 4) / δ
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨C, hC, hbound⟩ := exists_low_minus_decay A hA
  refine ⟨C, hC, ?_⟩
  intro T x hT hx
  have hT0 : 0 < T := by linarith
  have hx1 : 1 ≤ x := (Real.one_le_rpow hT (by linarith : 0 ≤ 1 + δ)).trans hx
  have hh : T^δ ≤ 1 + x / T := by
    have hp : T^δ * T = T^(1 + δ) := by
      rw [Real.rpow_add hT0, Real.rpow_one]
      ring
    have hd : T^δ ≤ x / T := (le_div_iff₀ hT0).mpr (by rw [hp]; exact hx)
    linarith
  have he : 3 + δ * (-A) ≤ -M := by
    have hd : δ * A = |M| + 4 := by dsimp [A]; field_simp
    linarith [le_abs_self M]
  calc
    _ ≤ C * T^3 * (1 + x / T)^(-A) := hbound T x hT hx1
    _ ≤ C * T^3 * (T^δ)^(-A) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hT0 δ) hh (by linarith)
    _ = C * T^(3 + δ * (-A)) := by
      rw [← Real.rpow_mul hT0.le, Real.rpow_add hT0, Real.rpow_ofNat]
      ring
    _ ≤ C * T^(-M) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT he) hC.le

end DirichletWeylBound.LowMinusDecay
