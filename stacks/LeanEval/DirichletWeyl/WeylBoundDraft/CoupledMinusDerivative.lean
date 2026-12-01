module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CoupledMinusDecay

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.CoupledMinusDerivative

open Complex MeasureTheory Set Filter CoupledMinusDecay BesselMinusSmooth BesselTransformSmooth LowMinusDecay
open scoped Topology ContDiff

noncomputable def weightConstant (j : ℕ) (hj : 1 ≤ j) (k : ℕ) : ℝ :=
  (exists_normalized_weight_bound j hj k).choose

lemma weightConstant_pos (j : ℕ) (hj : 1 ≤ j) (k : ℕ) : 0 < weightConstant j hj k :=
  (exists_normalized_weight_bound j hj k).choose_spec.1

lemma normalized_weight_le {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1 ≤ j)
    (k : ℕ) (t : ℝ) {y : ℝ} (hy : 0 < y) :
    y^k * ‖iteratedDeriv k (GL2AFEWeight.weight χ j t) y‖ ≤ weightConstant j hj k :=
  (exists_normalized_weight_bound j hj k).choose_spec.2 q χ t y hy

lemma weight_deriv_le {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1 ≤ j)
    (k : ℕ) (t : ℝ) {b y : ℝ} (hb : 0 < b) (hy : b ≤ y) :
    ‖iteratedDeriv k (GL2AFEWeight.weight χ j t) y‖ ≤ weightConstant j hj k / b^k := by
  apply (le_div_iff₀ (pow_pos hb k)).mpr
  calc
    _ = b^k * ‖iteratedDeriv k (GL2AFEWeight.weight χ j t) y‖ := by ring
    _ ≤ y^k * ‖iteratedDeriv k (GL2AFEWeight.weight χ j t) y‖ := by gcongr
    _ ≤ _ := normalized_weight_le χ j hj k t (hb.trans_le hy)

lemma measurable_weight_deriv {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1 ≤ j)
    (k : ℕ) {y : ℝ} (hy : 0 < y) :
    Measurable (fun t : ℝ => iteratedDeriv k (GL2AFEWeight.weight χ j t) y) := by
  simp_rw [GL2AFEWeightDerivative.iteratedDeriv_eq_lineDerivative χ j hj k _ (c := 2) (by norm_num) hy]
  have hm : Continuous (fun p : ℝ × ℝ => GL2AFEWeightDerivative.multiplier k (AFEWeight.line 2 p.2)) :=
    (GL2AFEWeightDerivative.differentiable_multiplier k).continuous.comp (by unfold AFEWeight.line; fun_prop)
  have hp : Continuous (fun p : ℝ × ℝ => (y : ℂ)^(-AFEWeight.line 2 p.2 - (k : ℂ))) :=
    (by unfold AFEWeight.line; fun_prop : Continuous (fun p : ℝ × ℝ => -AFEWeight.line 2 p.2 - (k : ℂ))).const_cpow
      (Or.inl (by exact_mod_cast hy.ne'))
  have hc : Continuous (fun p : ℝ × ℝ => GL2AFEWeightDerivative.integrand χ j k p.1 y (AFEWeight.line 2 p.2)) :=
    (hm.mul hp).mul (DiagonalMoment.continuous_weight_integrand χ j (by norm_num : (0 : ℝ) < 1))
  unfold GL2AFEWeightDerivative.lineDerivative
  exact measurable_const.mul hc.stronglyMeasurable.integral_prod_right'.measurable

noncomputable def spectralJet (T : ℝ) (k : ℕ) (x t : ℝ) : ℂ :=
  minusKernelJet (fun u : ℝ => SpectralTest.lowTest T (u : ℂ)) k x t

lemma spectralJet_neg (T : ℝ) (k : ℕ) (x t : ℝ) : spectralJet T k x (-t) = spectralJet T k x t := by
  have he : BesselK.K (I * ((2 * (-t) : ℝ) : ℂ)) = BesselK.K (I * ((2 * t : ℝ) : ℂ)) := by
    funext y
    simp only [mul_neg, Complex.ofReal_neg, BesselK.K_neg_order]
  simp only [spectralJet, minusKernelJet]
  rw [he]
  simp only [mul_neg, Real.sinh_neg, Complex.ofReal_neg, SpectralTest.lowTest_even]
  ring

lemma norm_spectralJet_le (T : ℝ) (k : ℕ) {a x : ℝ} (ha : 0 < a) (hx : a ≤ x) (t : ℝ) :
    ‖spectralJet T k x t‖ ≤ (2^(k+1) * kDerivativeConstant a k) *
      (‖SpectralTest.lowTest T (t : ℂ)‖ * (1 + |t|)^(k+2)) := by
  rcases le_total 0 t with ht | ht
  · exact norm_minusKernelJet_le _ k ha hx ht
  · have h := norm_minusKernelJet_le (fun u : ℝ => SpectralTest.lowTest T (u : ℂ)) k ha hx (neg_nonneg.mpr ht)
    change ‖spectralJet T k x (-t)‖ ≤ _ at h
    simpa only [spectralJet_neg, abs_neg, Complex.ofReal_neg, SpectralTest.lowTest_even] using h

noncomputable def jetIntegrand {q : ℕ} (χ : DirichletCharacter ℂ q) (T : ℝ)
    (k l m : ℕ) (x y₁ y₂ t : ℝ) : ℂ :=
  spectralJet T k x t * iteratedDeriv l (GL2AFEWeight.weight χ 1 t) y₁ *
    iteratedDeriv m (GL2AFEWeight.weight χ 2 t) y₂

noncomputable def jet {q : ℕ} (χ : DirichletCharacter ℂ q) (T : ℝ)
    (k l m : ℕ) (x y₁ y₂ : ℝ) : ℂ := ∫ t : ℝ, jetIntegrand χ T k l m x y₁ y₂ t

lemma jet_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (T x y₁ y₂ : ℝ) :
    jet χ T 0 0 0 x y₁ y₂ = CoupledMinusDecay.transform χ T y₁ y₂ x := by
  simp only [jet, jetIntegrand, spectralJet, minusKernelJet, iteratedDeriv_zero,
    CoupledMinusDecay.transform, CoupledMinusDecay.integrand, MinusBesselTransform.integrand]

noncomputable def localConstant (a b c : ℝ) (k l m : ℕ) : ℝ :=
  (2^(k+1) * kDerivativeConstant a k) * (weightConstant 1 (by norm_num) l / b^l) *
    (weightConstant 2 (by norm_num) m / c^m)

lemma localConstant_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (k l m : ℕ) :
    0 < localConstant a b c k l m := by
  unfold localConstant
  exact mul_pos (mul_pos (mul_pos (by positivity) (kDerivativeConstant_pos ha k))
    (div_pos (weightConstant_pos 1 (by norm_num) l) (pow_pos hb l)))
    (div_pos (weightConstant_pos 2 (by norm_num) m) (pow_pos hc m))

lemma norm_jetIntegrand_le {q : ℕ} (χ : DirichletCharacter ℂ q) (T : ℝ) (k l m : ℕ)
    {a b c x y₁ y₂ : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : a ≤ x) (hy₁ : b ≤ y₁) (hy₂ : c ≤ y₂) (t : ℝ) :
    ‖jetIntegrand χ T k l m x y₁ y₂ t‖ ≤ localConstant a b c k l m *
      (‖SpectralTest.lowTest T (t : ℂ)‖ * (1 + |t|)^(k+2)) := by
  have h₁ := weight_deriv_le χ 1 (by norm_num) l t hb hy₁
  have h₂ := weight_deriv_le χ 2 (by norm_num) m t hc hy₂
  have hK := norm_spectralJet_le T k ha hx t
  have hK0 := (norm_nonneg _).trans hK
  have h₁0 := (norm_nonneg _).trans h₁
  rw [jetIntegrand, norm_mul, norm_mul]
  calc
    _ ≤ ((2^(k+1) * kDerivativeConstant a k) * (‖SpectralTest.lowTest T (t : ℂ)‖ * (1 + |t|)^(k+2))) *
        (weightConstant 1 (by norm_num) l / b^l) * (weightConstant 2 (by norm_num) m / c^m) := by gcongr
    _ = _ := by unfold localConstant; ring

lemma measurable_jetIntegrand {q : ℕ} (χ : DirichletCharacter ℂ q) (T : ℝ) (k l m : ℕ)
    {x y₁ y₂ : ℝ} (hx : 0 < x) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    Measurable (jetIntegrand χ T k l m x y₁ y₂) := by
  have hK : Measurable (spectralJet T k x) :=
    (continuous_minusKernelJet _ (MinusBesselTransform.continuous_lowTest_real T) k hx).measurable
  exact (hK.mul (measurable_weight_deriv χ 1 (by norm_num) l hy₁)).mul
    (measurable_weight_deriv χ 2 (by norm_num) m hy₂)

lemma integrable_jetIntegrand {q : ℕ} (χ : DirichletCharacter ℂ q) {T : ℝ} (hT : 1 ≤ T)
    (k l m : ℕ) {x y₁ y₂ : ℝ} (hx : 0 < x) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    Integrable (jetIntegrand χ T k l m x y₁ y₂) :=
  ((lowTest_allPolynomialMoments hT (k+2)).const_mul (localConstant x y₁ y₂ k l m)).mono'
    (measurable_jetIntegrand χ T k l m hx hy₁ hy₂).aestronglyMeasurable
    (Eventually.of_forall (norm_jetIntegrand_le χ T k l m hx hy₁ hy₂ le_rfl le_rfl le_rfl))

lemma hasDerivAt_jetIntegrand_x {q : ℕ} (χ : DirichletCharacter ℂ q) (T : ℝ) (k l m : ℕ)
    {x : ℝ} (hx : 0 < x) (y₁ y₂ t : ℝ) :
    HasDerivAt (fun x => jetIntegrand χ T k l m x y₁ y₂ t) (jetIntegrand χ T (k+1) l m x y₁ y₂ t) x :=
  ((hasDerivAt_minusKernelJet _ k hx t).mul_const _).mul_const _

lemma hasDerivAt_jetIntegrand_y1 {q : ℕ} (χ : DirichletCharacter ℂ q) (T : ℝ) (k l m : ℕ)
    (x : ℝ) {y₁ : ℝ} (hy₁ : 0 < y₁) (y₂ t : ℝ) :
    HasDerivAt (fun y₁ => jetIntegrand χ T k l m x y₁ y₂ t) (jetIntegrand χ T k (l+1) m x y₁ y₂ t) y₁ :=
  ((hasDerivAt_iteratedDeriv (GL2AFEWeightDerivative.contDiffOn_weight χ 1 (by norm_num) t) l hy₁).const_mul _).mul_const _

lemma hasDerivAt_jetIntegrand_y2 {q : ℕ} (χ : DirichletCharacter ℂ q) (T : ℝ) (k l m : ℕ)
    (x y₁ : ℝ) {y₂ : ℝ} (hy₂ : 0 < y₂) (t : ℝ) :
    HasDerivAt (fun y₂ => jetIntegrand χ T k l m x y₁ y₂ t) (jetIntegrand χ T k l (m+1) x y₁ y₂ t) y₂ :=
  (hasDerivAt_iteratedDeriv (GL2AFEWeightDerivative.contDiffOn_weight χ 2 (by norm_num) t) m hy₂).const_mul _

lemma hasDerivAt_jet_x {q : ℕ} (χ : DirichletCharacter ℂ q) {T : ℝ} (hT : 1 ≤ T) (k l m : ℕ)
    {x y₁ y₂ : ℝ} (hx : 0 < x) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    HasDerivAt (fun x => jet χ T k l m x y₁ y₂) (jet χ T (k+1) l m x y₁ y₂) x := by
  have hn : Ioi (x/2) ∈ 𝓝 x := Ioi_mem_nhds (by linarith)
  have hmeas : ∀ᶠ z in 𝓝 x, AEStronglyMeasurable (jetIntegrand χ T k l m z y₁ y₂) volume := by
    filter_upwards [hn] with z hz
    exact (measurable_jetIntegrand χ T k l m (lt_trans (by positivity) hz) hy₁ hy₂).aestronglyMeasurable
  have hb : ∀ᵐ t : ℝ, ∀ z ∈ Ioi (x/2), ‖jetIntegrand χ T (k+1) l m z y₁ y₂ t‖ ≤
      localConstant (x/2) y₁ y₂ (k+1) l m * (‖SpectralTest.lowTest T (t : ℂ)‖ * (1 + |t|)^((k+1)+2)) := by
    apply Eventually.of_forall
    intro t z hz
    exact norm_jetIntegrand_le χ T (k+1) l m (by positivity) hy₁ hy₂ hz.le le_rfl le_rfl t
  have hd : ∀ᵐ t : ℝ, ∀ z ∈ Ioi (x/2),
      HasDerivAt (fun x => jetIntegrand χ T k l m x y₁ y₂ t) (jetIntegrand χ T (k+1) l m z y₁ y₂ t) z := by
    apply Eventually.of_forall
    intro t z hz
    exact hasDerivAt_jetIntegrand_x χ T k l m (lt_trans (by positivity) hz) y₁ y₂ t
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hn hmeas
    (integrable_jetIntegrand χ hT k l m hx hy₁ hy₂)
    (measurable_jetIntegrand χ T (k+1) l m hx hy₁ hy₂).aestronglyMeasurable hb
    ((lowTest_allPolynomialMoments hT ((k+1)+2)).const_mul _) hd).2

lemma hasDerivAt_jet_y1 {q : ℕ} (χ : DirichletCharacter ℂ q) {T : ℝ} (hT : 1 ≤ T) (k l m : ℕ)
    {x y₁ y₂ : ℝ} (hx : 0 < x) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    HasDerivAt (fun y₁ => jet χ T k l m x y₁ y₂) (jet χ T k (l+1) m x y₁ y₂) y₁ := by
  have hn : Ioi (y₁/2) ∈ 𝓝 y₁ := Ioi_mem_nhds (by linarith)
  have hmeas : ∀ᶠ z in 𝓝 y₁, AEStronglyMeasurable (jetIntegrand χ T k l m x z y₂) volume := by
    filter_upwards [hn] with z hz
    exact (measurable_jetIntegrand χ T k l m hx (lt_trans (by positivity) hz) hy₂).aestronglyMeasurable
  have hb : ∀ᵐ t : ℝ, ∀ z ∈ Ioi (y₁/2), ‖jetIntegrand χ T k (l+1) m x z y₂ t‖ ≤
      localConstant x (y₁/2) y₂ k (l+1) m * (‖SpectralTest.lowTest T (t : ℂ)‖ * (1 + |t|)^(k+2)) := by
    apply Eventually.of_forall
    intro t z hz
    exact norm_jetIntegrand_le χ T k (l+1) m hx (by positivity) hy₂ le_rfl hz.le le_rfl t
  have hd : ∀ᵐ t : ℝ, ∀ z ∈ Ioi (y₁/2),
      HasDerivAt (fun y₁ => jetIntegrand χ T k l m x y₁ y₂ t) (jetIntegrand χ T k (l+1) m x z y₂ t) z := by
    apply Eventually.of_forall
    intro t z hz
    exact hasDerivAt_jetIntegrand_y1 χ T k l m x (lt_trans (by positivity) hz) y₂ t
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hn hmeas
    (integrable_jetIntegrand χ hT k l m hx hy₁ hy₂)
    (measurable_jetIntegrand χ T k (l+1) m hx hy₁ hy₂).aestronglyMeasurable hb
    ((lowTest_allPolynomialMoments hT (k+2)).const_mul _) hd).2

lemma hasDerivAt_jet_y2 {q : ℕ} (χ : DirichletCharacter ℂ q) {T : ℝ} (hT : 1 ≤ T) (k l m : ℕ)
    {x y₁ y₂ : ℝ} (hx : 0 < x) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    HasDerivAt (fun y₂ => jet χ T k l m x y₁ y₂) (jet χ T k l (m+1) x y₁ y₂) y₂ := by
  have hn : Ioi (y₂/2) ∈ 𝓝 y₂ := Ioi_mem_nhds (by linarith)
  have hmeas : ∀ᶠ z in 𝓝 y₂, AEStronglyMeasurable (jetIntegrand χ T k l m x y₁ z) volume := by
    filter_upwards [hn] with z hz
    exact (measurable_jetIntegrand χ T k l m hx hy₁ (lt_trans (by positivity) hz)).aestronglyMeasurable
  have hb : ∀ᵐ t : ℝ, ∀ z ∈ Ioi (y₂/2), ‖jetIntegrand χ T k l (m+1) x y₁ z t‖ ≤
      localConstant x y₁ (y₂/2) k l (m+1) * (‖SpectralTest.lowTest T (t : ℂ)‖ * (1 + |t|)^(k+2)) := by
    apply Eventually.of_forall
    intro t z hz
    exact norm_jetIntegrand_le χ T k l (m+1) hx hy₁ (by positivity) le_rfl le_rfl hz.le t
  have hd : ∀ᵐ t : ℝ, ∀ z ∈ Ioi (y₂/2),
      HasDerivAt (fun y₂ => jetIntegrand χ T k l m x y₁ y₂ t) (jetIntegrand χ T k l (m+1) x y₁ z t) z := by
    apply Eventually.of_forall
    intro t z hz
    exact hasDerivAt_jetIntegrand_y2 χ T k l m x y₁ (lt_trans (by positivity) hz) t
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hn hmeas
    (integrable_jetIntegrand χ hT k l m hx hy₁ hy₂)
    (measurable_jetIntegrand χ T k l (m+1) hx hy₁ hy₂).aestronglyMeasurable hb
    ((lowTest_allPolynomialMoments hT (k+2)).const_mul _) hd).2

lemma iteratedDeriv_transform_x {q : ℕ} (χ : DirichletCharacter ℂ q) {T : ℝ} (hT : 1 ≤ T) (k : ℕ)
    {x y₁ y₂ : ℝ} (hx : 0 < x) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    iteratedDeriv k (fun x => CoupledMinusDecay.transform χ T y₁ y₂ x) x = jet χ T k 0 0 x y₁ y₂ := by
  rw [show (fun z => CoupledMinusDecay.transform χ T y₁ y₂ z) = (fun z => jet χ T 0 0 0 z y₁ y₂) from
    funext fun z => (jet_zero χ T z y₁ y₂).symm]
  exact iteratedDeriv_sequence (fun k z => jet χ T k 0 0 z y₁ y₂)
    (fun k z hz => hasDerivAt_jet_x χ hT k 0 0 hz hy₁ hy₂) k hx

lemma iteratedDeriv_transform_xy1 {q : ℕ} (χ : DirichletCharacter ℂ q) {T : ℝ} (hT : 1 ≤ T) (k l : ℕ)
    {x y₁ y₂ : ℝ} (hx : 0 < x) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    iteratedDeriv l (fun y₁ => iteratedDeriv k (fun x => CoupledMinusDecay.transform χ T y₁ y₂ x) x) y₁ =
      jet χ T k l 0 x y₁ y₂ := by
  have he : (fun z => iteratedDeriv k (fun x => CoupledMinusDecay.transform χ T z y₂ x) x) =ᶠ[𝓝 y₁]
      (fun z => jet χ T k 0 0 x z y₂) := by
    filter_upwards [Ioi_mem_nhds hy₁] with z hz
    exact iteratedDeriv_transform_x χ hT k hx hz hy₂
  rw [he.iteratedDeriv_eq]
  exact iteratedDeriv_sequence (fun l z => jet χ T k l 0 x z y₂)
    (fun l z hz => hasDerivAt_jet_y1 χ hT k l 0 hx hz hy₂) l hy₁

/-- All mixed ordinary derivatives are the genuinely differentiated spectral integral. -/
theorem iteratedDeriv_transform_mixed {q : ℕ} (χ : DirichletCharacter ℂ q) {T : ℝ} (hT : 1 ≤ T) (k l m : ℕ)
    {x y₁ y₂ : ℝ} (hx : 0 < x) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    iteratedDeriv m (fun y₂ => iteratedDeriv l (fun y₁ =>
      iteratedDeriv k (fun x => CoupledMinusDecay.transform χ T y₁ y₂ x) x) y₁) y₂ =
      jet χ T k l m x y₁ y₂ := by
  have he : (fun z => iteratedDeriv l (fun y₁ => iteratedDeriv k
      (fun x => CoupledMinusDecay.transform χ T y₁ z x) x) y₁) =ᶠ[𝓝 y₂]
      (fun z => jet χ T k l 0 x y₁ z) := by
    filter_upwards [Ioi_mem_nhds hy₂] with z hz
    exact iteratedDeriv_transform_xy1 χ hT k l hx hy₁ hz
  rw [he.iteratedDeriv_eq]
  exact iteratedDeriv_sequence (fun m z => jet χ T k l m x y₁ z)
    (fun m z hz => hasDerivAt_jet_y2 χ hT k l m hx hy₁ hz) m hy₂

lemma norm_spectralJet_exp_le_nonneg (T : ℝ) (k : ℕ) {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    ‖spectralJet T k x t‖ ≤ (2^(k+1) * kDerivativeConstant x k) *
      (‖SpectralTest.lowTest T (t : ℂ)‖ * (1+t)^(k+2)) * Real.exp (-x / (8*(1+t))) := by
  have hK := LowMinusDecay.norm_iteratedDeriv_K_imaginary_exp_le (show 0 ≤ 2*t by positivity) k hx
  have hC := (kDerivativeConstant_pos hx k).le
  have hs0 : 0 ≤ Real.sinh (Real.pi*t) := by positivity
  have he : Real.exp (-x / (4*(1+2*t))) ≤ Real.exp (-x / (8*(1+t))) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div]
    apply neg_le_neg
    apply div_le_div_of_nonneg_left hx.le (by positivity)
    linarith
  rw [spectralJet, minusKernelJet, norm_mul, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
  calc
    _ ≤ (kDerivativeConstant x k * (1+2*t)^(k+1) * Real.exp (-Real.pi*(2*t)/2) *
        Real.exp (-x/(4*(1+2*t)))) * Real.exp (Real.pi*t) * t * ‖SpectralTest.lowTest T (t : ℂ)‖ := by
      gcongr
      exact MinusBesselTransform.sinh_le_exp _
    _ = (kDerivativeConstant x k * (1+2*t)^(k+1)) * t * ‖SpectralTest.lowTest T (t : ℂ)‖ *
        Real.exp (-x/(4*(1+2*t))) := by
      have hc : Real.exp (-Real.pi*(2*t)/2) * Real.exp (Real.pi*t) = 1 := by
        rw [← Real.exp_add, show -Real.pi*(2*t)/2 + Real.pi*t = 0 by ring, Real.exp_zero]
      calc
        _ = ((kDerivativeConstant x k * (1+2*t)^(k+1)) * t * ‖SpectralTest.lowTest T (t : ℂ)‖ *
            Real.exp (-x/(4*(1+2*t)))) * (Real.exp (-Real.pi*(2*t)/2) * Real.exp (Real.pi*t)) := by ring
        _ = _ := by rw [hc, mul_one]
    _ ≤ (kDerivativeConstant x k * (2*(1+t))^(k+1)) * (1+t) * ‖SpectralTest.lowTest T (t : ℂ)‖ *
        Real.exp (-x/(8*(1+t))) := by gcongr <;> linarith
    _ = _ := by rw [mul_pow, show k+2=(k+1)+1 by omega, pow_succ]; ring

lemma norm_spectralJet_exp_le (T : ℝ) (k : ℕ) {x : ℝ} (hx : 0 < x) (t : ℝ) :
    ‖spectralJet T k x t‖ ≤ (2^(k+1) * kDerivativeConstant x k) *
      (‖SpectralTest.lowTest T (t : ℂ)‖ * (1+|t|)^(k+2)) * Real.exp (-x / (8*(1+|t|))) := by
  rcases le_total 0 t with ht | ht
  · simpa only [abs_of_nonneg ht] using norm_spectralJet_exp_le_nonneg T k hx ht
  · have h := norm_spectralJet_exp_le_nonneg T k hx (neg_nonneg.mpr ht)
    simpa only [spectralJet_neg, abs_of_nonpos ht, Complex.ofReal_neg, SpectralTest.lowTest_even] using h

lemma kDerivativeConstant_le_one (k : ℕ) {x : ℝ} (hx : 1 ≤ x) : kDerivativeConstant x k ≤ kDerivativeConstant 1 k := by
  unfold kDerivativeConstant
  gcongr

lemma norm_normalized_jetIntegrand_le {q : ℕ} (χ : DirichletCharacter ℂ q) (T : ℝ) (k l m : ℕ)
    (x : ℝ) {y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (t : ℝ) :
    (y₁^l * y₂^m) * ‖jetIntegrand χ T k l m x y₁ y₂ t‖ ≤
      (weightConstant 1 (by norm_num) l * weightConstant 2 (by norm_num) m) * ‖spectralJet T k x t‖ := by
  have h₁ := normalized_weight_le χ 1 (by norm_num) l t hy₁
  have h₂ := normalized_weight_le χ 2 (by norm_num) m t hy₂
  have h₁0 := (weightConstant_pos 1 (by norm_num) l).le
  rw [jetIntegrand, norm_mul, norm_mul]
  calc
    _ = ‖spectralJet T k x t‖ * (y₁^l * ‖iteratedDeriv l (GL2AFEWeight.weight χ 1 t) y₁‖) *
        (y₂^m * ‖iteratedDeriv m (GL2AFEWeight.weight χ 2 t) y₂‖) := by ring
    _ ≤ ‖spectralJet T k x t‖ * weightConstant 1 (by norm_num) l * weightConstant 2 (by norm_num) m := by
      gcongr
    _ = _ := by ring

noncomputable def decayConstant (k l m n : ℕ) : ℝ :=
  (weightConstant 1 (by norm_num) l * weightConstant 2 (by norm_num) m) *
    (2^(k+1) * kDerivativeConstant 1 k) * decayTradeConstant n

lemma decayConstant_pos (k l m n : ℕ) : 0 < decayConstant k l m n := by
  unfold decayConstant
  exact mul_pos (mul_pos (mul_pos (weightConstant_pos 1 (by norm_num) l) (weightConstant_pos 2 (by norm_num) m))
    (mul_pos (by positivity) (kDerivativeConstant_pos (by norm_num) k))) (decayTradeConstant_pos n)

lemma norm_normalized_jetIntegrand_decay {q : ℕ} (χ : DirichletCharacter ℂ q) {T : ℝ} (hT : 1 ≤ T)
    (k l m n : ℕ) {x y₁ y₂ : ℝ} (hx : 1 ≤ x) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (t : ℝ) :
    (y₁^l * y₂^m) * ‖jetIntegrand χ T k l m x y₁ y₂ t‖ ≤
      (decayConstant k l m n * T^k / (1 + x / T)^n) * scaledLowMomentIntegrand T (n+k) t := by
  have hx0 : 0 < x := by linarith
  have hT0 : 0 < T := by linarith
  have hW := mul_pos (weightConstant_pos 1 (by norm_num) l) (weightConstant_pos 2 (by norm_num) m)
  have hD := (kDerivativeConstant_pos (by norm_num : (0 : ℝ) < 1) k).le
  have hw : 0 < (1+x/T)^n := by positivity
  have he : Real.exp (-x/(8*(1+|t|))) ≤ decayTradeConstant n * (1+|t|/T)^n / (1+x/T)^n := by
    apply (le_div_iff₀ hw).mpr
    simpa only [mul_comm] using scaled_weight_exp_trade n hT hx0.le (abs_nonneg t)
  have hh : 1+|t| ≤ T*(1+|t|/T) := by
    rw [mul_add, mul_one, mul_div_cancel₀ _ hT0.ne']
    linarith
  have hpow : (1+|t|)^(k+2) ≤ (1+|t|)^2 * (T^k * (1+|t|/T)^k) := by
    calc
      _ = (1+|t|)^k * (1+|t|)^2 := by rw [pow_add]
      _ ≤ (T*(1+|t|/T))^k * (1+|t|)^2 := by gcongr
      _ = _ := by rw [mul_pow]; ring
  calc
    _ ≤ (weightConstant 1 (by norm_num) l * weightConstant 2 (by norm_num) m) *
        ((2^(k+1) * kDerivativeConstant x k) * (‖SpectralTest.lowTest T (t : ℂ)‖ * (1+|t|)^(k+2)) *
          Real.exp (-x/(8*(1+|t|)))) := (norm_normalized_jetIntegrand_le χ T k l m x hy₁ hy₂ t).trans
            (mul_le_mul_of_nonneg_left (norm_spectralJet_exp_le T k hx0 t) hW.le)
    _ ≤ (weightConstant 1 (by norm_num) l * weightConstant 2 (by norm_num) m) *
        ((2^(k+1) * kDerivativeConstant 1 k) *
          (‖SpectralTest.lowTest T (t : ℂ)‖ * ((1+|t|)^2 * (T^k * (1+|t|/T)^k))) *
          (decayTradeConstant n * (1+|t|/T)^n / (1+x/T)^n)) := by
      gcongr
      exact kDerivativeConstant_le_one k hx
    _ = _ := by unfold decayConstant scaledLowMomentIntegrand; rw [pow_add]; ring

/-- All normalized y jets have rapid spatial decay; k x-derivatives cost only T^k. -/
theorem norm_jet_decay_nat {q : ℕ} (χ : DirichletCharacter ℂ q) {T : ℝ} (hT : 1 ≤ T)
    (k l m n : ℕ) {x y₁ y₂ : ℝ} (hx : 1 ≤ x) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    (y₁^l * y₂^m) * ‖jet χ T k l m x y₁ y₂‖ ≤
      (decayConstant k l m n * lowMomentConstant (n+k)) * T^(k+3) * (1+x/T)^(-(n : ℝ)) := by
  have hx0 : 0 < x := by linarith
  have hT0 : 0 < T := by linarith
  have hC := (decayConstant_pos k l m n).le
  have hn (t : ℝ) : ‖((y₁^l * y₂^m : ℝ) : ℂ) * jetIntegrand χ T k l m x y₁ y₂ t‖ =
      (y₁^l * y₂^m) * ‖jetIntegrand χ T k l m x y₁ y₂ t‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < y₁^l * y₂^m)]
  have hb := norm_integral_le_of_norm_le
    ((integrable_scaledLowMomentIntegrand hT (n+k)).const_mul (decayConstant k l m n * T^k / (1+x/T)^n))
    (Eventually.of_forall fun t => by
      rw [hn]
      exact norm_normalized_jetIntegrand_decay χ hT k l m n hx hy₁ hy₂ t)
  rw [integral_const_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < y₁^l * y₂^m), integral_const_mul] at hb
  rw [Real.rpow_neg (by positivity : 0 ≤ 1+x/T), Real.rpow_natCast, ← div_eq_mul_inv]
  calc
    _ ≤ (decayConstant k l m n * T^k / (1+x/T)^n) * (lowMomentConstant (n+k) * T^3) :=
      hb.trans (mul_le_mul_of_nonneg_left (integral_scaledLowMoment_le hT (n+k)) (by positivity))
    _ = _ := by rw [pow_add]; ring

theorem exists_jet_decay (k l m : ℕ) (A : ℝ) (_hA : 0 < A) : ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (T x y₁ y₂ : ℝ),
    1 ≤ T → 1 ≤ x → 0 < y₁ → 0 < y₂ →
      (y₁^l * y₂^m) * ‖jet χ T k l m x y₁ y₂‖ ≤ C * T^(k+3) * (1+x/T)^(-A) := by
  obtain ⟨n, hn⟩ := exists_nat_ge A
  refine ⟨decayConstant k l m n * lowMomentConstant (n+k),
    mul_pos (decayConstant_pos k l m n) (lowMomentConstant_pos (n+k)), ?_⟩
  intro q χ T x y₁ y₂ hT hx hy₁ hy₂
  have hx0 : 0 < x := by linarith
  have hT0 : 0 < T := by linarith
  have hC := (mul_pos (decayConstant_pos k l m n) (lowMomentConstant_pos (n+k))).le
  exact (norm_jet_decay_nat χ hT k l m n hx hy₁ hy₂).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (div_nonneg hx0.le hT0.le)) (by linarith)) (by positivity))

/-- Actual mixed ordinary derivatives, normalized in y1,y2, obey uniform rapid x-decay. -/
theorem exists_mixed_derivative_decay (k l m : ℕ) (A : ℝ) (hA : 0 < A) : ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (T x y₁ y₂ : ℝ),
    1 ≤ T → 1 ≤ x → 0 < y₁ → 0 < y₂ →
      (y₁^l * y₂^m) * ‖iteratedDeriv m (fun y₂ => iteratedDeriv l (fun y₁ =>
        iteratedDeriv k (fun x => CoupledMinusDecay.transform χ T y₁ y₂ x) x) y₁) y₂‖ ≤
          C * T^(k+3) * (1+x/T)^(-A) := by
  obtain ⟨C, hC, hb⟩ := exists_jet_decay k l m A hA
  refine ⟨C, hC, ?_⟩
  intro q χ T x y₁ y₂ hT hx hy₁ hy₂
  rw [iteratedDeriv_transform_mixed χ hT k l m (by linarith) hy₁ hy₂]
  exact hb q χ T x y₁ y₂ hT hx hy₁ hy₂

end DirichletWeylBound.CoupledMinusDerivative
