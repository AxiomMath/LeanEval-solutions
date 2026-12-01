module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AFEWeight

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.GL2AFEWeight

open Complex MeasureTheory Filter Set
open scoped Topology

/-- The actual pair of Gamma factors at the two spectral parameters. -/
noncomputable def pairRatio {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (z : ℂ) : ℂ :=
  (χ.gammaFactor (AFEWeight.criticalPoint t + z) / χ.gammaFactor (AFEWeight.criticalPoint t)) *
    (χ.gammaFactor (AFEWeight.criticalPoint (-t) + z) / χ.gammaFactor (AFEWeight.criticalPoint (-t)))

noncomputable def integrand {q : ℕ} (χ : DirichletCharacter ℂ q)
    (j : ℕ) (t y : ℝ) (z : ℂ) : ℂ :=
  (y : ℂ) ^ (-z) * (pairRatio χ t z) ^ j * exp (((2 * j : ℕ) : ℂ) * z ^ 2) / z

noncomputable def weight {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (t y : ℝ) : ℂ :=
  (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * VerticalContour.verticalIntegral (integrand χ j t y) 2

/-- The Gaussian envelope absorbs both Gamma shifts and any coefficient polynomial. -/
noncomputable def envelope (j k : ℕ) (v : ℝ) : ℝ :=
  (1 + |v|) ^ k * Real.exp (12 * (j : ℝ) * |v| - 2 * (j : ℝ) * v ^ 2)

theorem pairRatio_neg {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (z : ℂ) :
    pairRatio χ (-t) z = pairRatio χ t z := by
  simp only [pairRatio, neg_neg, mul_comm]

theorem integrand_neg {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (t y : ℝ) (z : ℂ) :
    integrand χ j (-t) y z = integrand χ j t y z := by rw [integrand, pairRatio_neg]; rfl

theorem weight_neg {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (t y : ℝ) :
    weight χ j (-t) y = weight χ j t y := by
  unfold weight VerticalContour.verticalIntegral
  simp only [integrand_neg]

theorem envelope_nonneg (j k : ℕ) (v : ℝ) : 0 ≤ envelope j k v := by unfold envelope; positivity

theorem envelope_le_gaussian (j k : ℕ) (hj : 1 ≤ j) (v : ℝ) :
    envelope j k v ≤ Real.exp (((k : ℝ) + 12 * j) ^ 2 / 2) * Real.exp (-(1 / 2 : ℝ) * v ^ 2) := by
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hp : (1 + |v|) ^ k ≤ Real.exp ((k : ℝ) * |v|) := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + |v|)
      (by simpa [add_comm] using Real.add_one_le_exp |v|) k
    simpa only [← Real.exp_nat_mul] using h
  have he : (k : ℝ) * |v| + (12 * (j : ℝ) * |v| - 2 * (j : ℝ) * v ^ 2) ≤
      ((k : ℝ) + 12 * j) ^ 2 / 2 - (1 / 2 : ℝ) * v ^ 2 := by
    nlinarith [sq_nonneg (|v| - ((k : ℝ) + 12 * j)), sq_abs v,
      mul_nonneg (show 0 ≤ 2 * (j : ℝ) - 1 by linarith) (sq_nonneg v)]
  calc
    envelope j k v ≤ Real.exp ((k : ℝ) * |v|) *
        Real.exp (12 * (j : ℝ) * |v| - 2 * (j : ℝ) * v ^ 2) :=
      mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
    _ = Real.exp ((k : ℝ) * |v| + (12 * (j : ℝ) * |v| - 2 * (j : ℝ) * v ^ 2)) :=
      (Real.exp_add _ _).symm
    _ ≤ Real.exp (((k : ℝ) + 12 * j) ^ 2 / 2 - (1 / 2 : ℝ) * v ^ 2) := Real.exp_le_exp.mpr he
    _ = _ := by simp only [Real.exp_sub, neg_mul, Real.exp_neg, div_eq_mul_inv]

theorem integrable_envelope (j k : ℕ) (hj : 1 ≤ j) : Integrable (envelope j k) := by
  apply ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
    (Real.exp (((k : ℝ) + 12 * j) ^ 2 / 2))).mono'
    (by apply Continuous.aestronglyMeasurable; unfold envelope; fun_prop)
  exact Eventually.of_forall fun v => by
    rw [Real.norm_of_nonneg (envelope_nonneg j k v)]
    exact envelope_le_gaussian j k hj v

theorem envelope_tendsto (j k : ℕ) (hj : 1 ≤ j) :
    Tendsto (envelope j k) (cocompact ℝ) (𝓝 0) := by
  have h := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (by norm_num : (0 : ℝ) < 1 / 2) 0
  simp only [Real.rpow_zero, one_mul] at h
  apply squeeze_zero (envelope_nonneg j k) (envelope_le_gaussian j k hj)
  simpa using h.const_mul (Real.exp (((k : ℝ) + 12 * j) ^ 2 / 2))

theorem differentiableAt_pairRatio {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)
    {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ (pairRatio χ t) z := by
  have hg (u : ℝ) := (AFEWeight.differentiableAt_gammaFactor χ
    (s := AFEWeight.criticalPoint u + z)
    (by simp only [AFEWeight.criticalPoint, add_re, div_ofNat_re, one_re, mul_re,
      I_re, I_im, ofReal_re, ofReal_im]; linarith)).comp z
        (differentiableAt_const (AFEWeight.criticalPoint u) |>.add differentiableAt_id)
  exact (hg t |>.div_const _).mul (hg (-t) |>.div_const _)

theorem differentiableAt_integrand {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (t : ℝ)
    {y : ℝ} (hy : 0 < y) {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (integrand χ j t y) z := by
  have hz0 : z ≠ 0 := by intro he; simp [he] at hz
  have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  exact ((((differentiableAt_id.neg).const_cpow (Or.inl hy0)).mul
    ((differentiableAt_pairRatio χ t hz).pow j)).mul
      (((differentiableAt_id.pow 2).const_mul ((2 * j : ℕ) : ℂ)).cexp)).div differentiableAt_id hz0

theorem holomorphic_integrand {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (t : ℝ)
    {y : ℝ} (hy : 0 < y) : DifferentiableOn ℂ (integrand χ j t y) {z | 0 < z.re} :=
  fun _ hz => (differentiableAt_integrand χ j t hy hz).differentiableWithinAt

theorem continuous_line_integrand {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (t : ℝ)
    {y c : ℝ} (hy : 0 < y) (hc : 0 < c) :
    Continuous (fun v : ℝ => integrand χ j t y (AFEWeight.line c v)) := by
  apply (holomorphic_integrand χ j t hy).continuousOn.comp_continuous (by unfold AFEWeight.line; fun_prop)
  intro v
  simpa [AFEWeight.line] using hc

theorem norm_integrand {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (t : ℝ)
    {y : ℝ} (hy : 0 < y) (c v : ℝ) :
    ‖integrand χ j t y (AFEWeight.line c v)‖ = y ^ (-c) * ‖pairRatio χ t (AFEWeight.line c v)‖ ^ j *
      Real.exp (2 * (j : ℝ) * (c ^ 2 - v ^ 2)) / ‖AFEWeight.line c v‖ := by
  rw [integrand, norm_div, norm_mul, norm_mul, norm_pow,
    Complex.norm_cpow_eq_rpow_re_of_pos hy, Complex.norm_exp]
  congr 2
  · simp [AFEWeight.line]
  · congr 1
    simp [AFEWeight.line, pow_two]

theorem norm_integrand_le_of_pair_bound {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (t : ℝ)
    {y c B : ℝ} (hy : 0 < y) (hc : 0 < c) (hB : 0 ≤ B) (v : ℝ)
    (hpair : ‖pairRatio χ t (AFEWeight.line c v)‖ ^ j ≤ B) :
    ‖integrand χ j t y (AFEWeight.line c v)‖ ≤
      y ^ (-c) * B * Real.exp (2 * (j : ℝ) * c ^ 2) * Real.exp (-2 * (j : ℝ) * v ^ 2) / c := by
  rw [norm_integrand χ j t hy]
  calc
    _ ≤ (y ^ (-c) * B * Real.exp (2 * (j : ℝ) * (c ^ 2 - v ^ 2))) / ‖AFEWeight.line c v‖ := by
      gcongr
    _ ≤ (y ^ (-c) * B * Real.exp (2 * (j : ℝ) * (c ^ 2 - v ^ 2))) / c :=
      div_le_div_of_nonneg_left (by positivity) hc (AFEWeight.realPart_le_norm_line c v)
    _ = _ := by
      rw [show 2 * (j : ℝ) * (c ^ 2 - v ^ 2) =
        2 * (j : ℝ) * c ^ 2 + (-2 * (j : ℝ) * v ^ 2) by ring, Real.exp_add]
      ring

theorem norm_pairRatio_le {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (z : ℂ)
    {A B : ℝ} (hA : 0 ≤ A)
    (ha : ‖χ.gammaFactor (AFEWeight.criticalPoint t + z)‖ ≤ A * ‖χ.gammaFactor (AFEWeight.criticalPoint t)‖)
    (hb : ‖χ.gammaFactor (AFEWeight.criticalPoint (-t) + z)‖ ≤ B * ‖χ.gammaFactor (AFEWeight.criticalPoint (-t))‖) :
    ‖pairRatio χ t z‖ ≤ A * B := by
  have hp := norm_pos_iff.mpr (AFEWeight.gammaFactor_critical_ne_zero χ t)
  have hn := norm_pos_iff.mpr (AFEWeight.gammaFactor_critical_ne_zero χ (-t))
  rw [pairRatio, norm_mul, norm_div, norm_div]
  exact mul_le_mul ((div_le_iff₀ hp).mpr ha) ((div_le_iff₀ hn).mpr hb) (by positivity) hA

/-- A positive compact strip has a Gaussian majorant for the actual paired weight. -/
theorem exists_strip_majorant {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (_hj : 1 ≤ j) (t : ℝ)
    {y a b : ℝ} (hy : 0 < y) (ha : 0 < a) (hab : a ≤ b) :
    ∃ A : ℝ, 0 < A ∧ ∀ c ∈ Icc a b, ∀ v : ℝ,
      ‖integrand χ j t y (AFEWeight.line c v)‖ ≤ A * envelope j 0 v := by
  obtain ⟨K, hK, hgamma⟩ := CompletedKernelGrowth.exists_gammaFactor_bound (b + 1) (by linarith)
  have hcont : ContinuousOn (fun c : ℝ => y ^ (-c) * Real.exp (2 * (j : ℝ) * c ^ 2) / c) (Icc a b) := by
    apply ContinuousOn.div
      (((Real.continuous_const_rpow hy.ne').comp continuous_neg).mul
        (by fun_prop)).continuousOn continuousOn_id
    intro c hc
    exact ne_of_gt (ha.trans_le hc.1)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hdp : 0 < ‖χ.gammaFactor (AFEWeight.criticalPoint t)‖ :=
    norm_pos_iff.mpr (AFEWeight.gammaFactor_critical_ne_zero χ t)
  have hdn : 0 < ‖χ.gammaFactor (AFEWeight.criticalPoint (-t))‖ :=
    norm_pos_iff.mpr (AFEWeight.gammaFactor_critical_ne_zero χ (-t))
  let B := (K / ‖χ.gammaFactor (AFEWeight.criticalPoint t)‖) *
    (K / ‖χ.gammaFactor (AFEWeight.criticalPoint (-t))‖)
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨(|M| + 1) * B ^ j, by positivity, ?_⟩
  intro c hc v
  have hc0 : 0 < c := ha.trans_le hc.1
  have hg (u : ℝ) : ‖χ.gammaFactor (AFEWeight.criticalPoint u + AFEWeight.line c v)‖ ≤ K :=
    hgamma χ _ (by simp [AFEWeight.criticalPoint, AFEWeight.line]; linarith)
      (by simp [AFEWeight.criticalPoint, AFEWeight.line]; linarith [hc.2])
  have hp : ‖pairRatio χ t (AFEWeight.line c v)‖ ≤ B :=
    norm_pairRatio_le χ t _ (by positivity)
      (by simpa only [div_mul_cancel₀ _ hdp.ne'] using hg t)
      (by simpa only [div_mul_cancel₀ _ hdn.ne'] using hg (-t))
  have h := norm_integrand_le_of_pair_bound χ j t hy hc0 (B := B ^ j) (by positivity) v
    (pow_le_pow_left₀ (norm_nonneg _) hp j)
  have hf : y ^ (-c) * Real.exp (2 * (j : ℝ) * c ^ 2) / c ≤ |M| + 1 := by
    calc
      _ ≤ ‖y ^ (-c) * Real.exp (2 * (j : ℝ) * c ^ 2) / c‖ := le_abs_self _
      _ ≤ M := hM c hc
      _ ≤ |M| + 1 := by linarith [le_abs_self M]
  have he : Real.exp (-2 * (j : ℝ) * v ^ 2) ≤ envelope j 0 v := by
    simp only [envelope, pow_zero, one_mul]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (abs_nonneg v)]
  calc
    _ ≤ y ^ (-c) * B ^ j * Real.exp (2 * (j : ℝ) * c ^ 2) * Real.exp (-2 * (j : ℝ) * v ^ 2) / c := h
    _ = (y ^ (-c) * Real.exp (2 * (j : ℝ) * c ^ 2) / c) * B ^ j *
        Real.exp (-2 * (j : ℝ) * v ^ 2) := by ring
    _ ≤ (|M| + 1) * B ^ j * envelope j 0 v := by gcongr

/-- Absolute integrability holds on every positive line when j is positive. -/
theorem integrable_line {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1 ≤ j) (t : ℝ)
    {y c : ℝ} (hy : 0 < y) (hc : 0 < c) :
    Integrable (fun v : ℝ => integrand χ j t y (AFEWeight.line c v)) := by
  obtain ⟨A, hA, hbound⟩ := exists_strip_majorant χ j hj t hy hc le_rfl
  apply ((integrable_envelope j 0 hj).const_mul A).mono'
    (continuous_line_integrand χ j t hy hc).aestronglyMeasurable
  exact Eventually.of_forall (hbound c ⟨le_rfl, le_rfl⟩)

/-- Every two positive Mellin lines give the same integral. -/
theorem positive_line_independent {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1 ≤ j) (t : ℝ)
    {y a b : ℝ} (hy : 0 < y) (ha : 0 < a) (hb : 0 < b) :
    VerticalContour.verticalIntegral (integrand χ j t y) a =
      VerticalContour.verticalIntegral (integrand χ j t y) b := by
  suffices h : ∀ a b : ℝ, 0 < a → a ≤ b →
      VerticalContour.verticalIntegral (integrand χ j t y) a =
        VerticalContour.verticalIntegral (integrand χ j t y) b by
    rcases le_total a b with hab | hba
    · exact h a b ha hab
    · exact (h b a hb hba).symm
  intro a b ha hab
  obtain ⟨A, hA, hbound⟩ := exists_strip_majorant χ j hj t hy ha hab
  have ht : Tendsto (fun v : ℝ => A * envelope j 0 v) (cocompact ℝ) (𝓝 0) := by
    simpa using (envelope_tendsto j 0 hj).const_mul A
  apply VerticalContour.vertical_integral_eq_of_majorant _ a b ?_ _
    ((integrable_envelope j 0 hj).const_mul A) ?_
    (ht.mono_left atTop_le_cocompact) (ht.mono_left atBot_le_cocompact)
  · apply (holomorphic_integrand χ j t hy).mono
    intro z hz
    change z.re ∈ Set.uIcc a b at hz
    rw [uIcc_of_le hab] at hz
    exact ha.trans_le hz.1
  · intro c hc v
    rw [uIcc_of_le hab] at hc
    exact hbound c hc v

theorem weight_eq_line {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1 ≤ j) (t : ℝ)
    {y c : ℝ} (hy : 0 < y) (hc : 0 < c) :
    weight χ j t y = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
      VerticalContour.verticalIntegral (integrand χ j t y) c := by
  rw [weight, positive_line_independent χ j hj t hy (by norm_num : (0 : ℝ) < 2) hc]

/-- Integrating a pointwise envelope bound controls the actual weight. -/
theorem norm_weight_le_of_line_bound {q : ℕ} (χ : DirichletCharacter ℂ q)
    (j : ℕ) (hj : 1 ≤ j) (t : ℝ) {y c A : ℝ} (hy : 0 < y) (hc : 0 < c) (k : ℕ)
    (hbound : ∀ v : ℝ, ‖integrand χ j t y (AFEWeight.line c v)‖ ≤ A * envelope j k v) :
    ‖weight χ j t y‖ ≤ (2 * Real.pi)⁻¹ * A * (∫ v : ℝ, envelope j k v) := by
  have hint : ‖VerticalContour.verticalIntegral (integrand χ j t y) c‖ ≤
      A * (∫ v : ℝ, envelope j k v) := by
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le ((integrable_envelope j k hj).const_mul A)
      (Eventually.of_forall hbound)
  rw [weight_eq_line χ j hj t hy hc, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹)]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hint
    (show 0 ≤ (2 * Real.pi)⁻¹ by positivity)

/-- A powered pair-ratio estimate transfers directly to the Mellin weight. -/
theorem norm_weight_le_of_pair_shift {q : ℕ} (χ : DirichletCharacter ℂ q)
    (j : ℕ) (hj : 1 ≤ j) (t : ℝ) {y c C μ : ℝ} (hy : 0 < y) (hc : 0 < c)
    (hC : 0 ≤ C) (k : ℕ)
    (hpair : ∀ v : ℝ, ‖pairRatio χ t (AFEWeight.line c v)‖ ^ j ≤
      C * (1 + |t|) ^ μ * (1 + |v|) ^ k * Real.exp (12 * (j : ℝ) * |v|)) :
    ‖weight χ j t y‖ ≤
      ((2 * Real.pi)⁻¹ * (C * Real.exp (2 * (j : ℝ) * c ^ 2) / c) *
        (|∫ v : ℝ, envelope j k v| + 1)) * (1 + |t|) ^ μ * y ^ (-c) := by
  let A : ℝ := y ^ (-c) * C * (1 + |t|) ^ μ * Real.exp (2 * (j : ℝ) * c ^ 2) / c
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hb (v : ℝ) : ‖integrand χ j t y (AFEWeight.line c v)‖ ≤ A * envelope j k v := by
    have h := norm_integrand_le_of_pair_bound χ j t hy hc
      (B := C * (1 + |t|) ^ μ * (1 + |v|) ^ k * Real.exp (12 * (j : ℝ) * |v|))
      (by positivity) v (hpair v)
    calc
      _ ≤ y ^ (-c) * (C * (1 + |t|) ^ μ * (1 + |v|) ^ k * Real.exp (12 * (j : ℝ) * |v|)) *
          Real.exp (2 * (j : ℝ) * c ^ 2) * Real.exp (-2 * (j : ℝ) * v ^ 2) / c := h
      _ = A * envelope j k v := by
        dsimp [A, envelope]
        rw [sub_eq_add_neg, Real.exp_add]
        simp only [neg_mul]
        ring
  calc
    _ ≤ (2 * Real.pi)⁻¹ * A * (∫ v : ℝ, envelope j k v) :=
      norm_weight_le_of_line_bound χ j hj t hy hc k hb
    _ ≤ (2 * Real.pi)⁻¹ * A * (|∫ v : ℝ, envelope j k v| + 1) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [le_abs_self (∫ v : ℝ, envelope j k v)]
    _ = _ := by dsimp [A]; ring

/-- Two single-Gamma bounds become a bound with twice the power. -/
theorem norm_pairRatio_pow_le_of_gamma_bound {q : ℕ} (χ : DirichletCharacter ℂ q)
    (j : ℕ) (t : ℝ) (z : ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hp : ‖χ.gammaFactor (AFEWeight.criticalPoint t + z)‖ ≤ B * ‖χ.gammaFactor (AFEWeight.criticalPoint t)‖)
    (hn : ‖χ.gammaFactor (AFEWeight.criticalPoint (-t) + z)‖ ≤ B * ‖χ.gammaFactor (AFEWeight.criticalPoint (-t))‖) :
    ‖pairRatio χ t z‖ ^ j ≤ B ^ (2 * j) := by
  calc
    _ ≤ (B * B) ^ j := pow_le_pow_left₀ (norm_nonneg _) (norm_pairRatio_le χ t z hB hp hn) j
    _ = _ := by rw [← pow_two, pow_mul]

/-- A uniform single-Gamma shift estimate gives the exact paired height and envelope exponents. -/
theorem pair_shift_of_gamma_shift {q : ℕ} (χ : DirichletCharacter ℂ q)
    (j m : ℕ) (t : ℝ) {c C μ : ℝ} (hC : 0 ≤ C)
    (hgamma : ∀ u v : ℝ, ‖χ.gammaFactor (AFEWeight.criticalPoint u + AFEWeight.line c v)‖ ≤
      C * (1 + |u|) ^ μ * (1 + |v|) ^ m * Real.exp (6 * |v|) *
        ‖χ.gammaFactor (AFEWeight.criticalPoint u)‖) (v : ℝ) :
    ‖pairRatio χ t (AFEWeight.line c v)‖ ^ j ≤
      C ^ (2 * j) * (1 + |t|) ^ (μ * ((2 * j : ℕ) : ℝ)) * (1 + |v|) ^ (2 * j * m) *
        Real.exp (12 * (j : ℝ) * |v|) := by
  have hp := norm_pairRatio_pow_le_of_gamma_bound χ j t (AFEWeight.line c v)
    (B := C * (1 + |t|) ^ μ * (1 + |v|) ^ m * Real.exp (6 * |v|)) (by positivity)
    (hgamma t v) (by simpa only [abs_neg] using hgamma (-t) v)
  calc
    _ ≤ (C * (1 + |t|) ^ μ * (1 + |v|) ^ m * Real.exp (6 * |v|)) ^ (2 * j) := hp
    _ = _ := by
      rw [mul_pow, mul_pow, mul_pow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ 1 + |t|),
        ← pow_mul, ← Real.exp_nat_mul]
      rw [show m * (2 * j) = 2 * j * m by ring]
      congr 1
      congr 1
      push_cast
      ring

/-- Every positive integer right shift gives arbitrary polynomial decay of the paired weight. -/
theorem exists_weight_decay (j : ℕ) (hj : 1 ≤ j) (m : ℕ) (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (t y : ℝ), 0 < y →
      ‖weight χ j t y‖ ≤ C * (1 + |t|) ^ (2 * j * m) * y ^ (-(2 * (m : ℝ))) := by
  obtain ⟨C, hC, hshift⟩ := GammaFactorShift.exists_gammaFactor_integer_shift m
  have hc : 0 < 2 * (m : ℝ) := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  refine ⟨(2 * Real.pi)⁻¹ * (C ^ (2 * j) * Real.exp (2 * (j : ℝ) * (2 * (m : ℝ)) ^ 2) / (2 * (m : ℝ))) *
    (|∫ v : ℝ, envelope j (2 * j * m) v| + 1), by positivity, ?_⟩
  intro q χ t y hy
  have hb (u v : ℝ) : ‖χ.gammaFactor (AFEWeight.criticalPoint u + AFEWeight.line (2 * (m : ℝ)) v)‖ ≤
      C * (1 + |u|) ^ (m : ℝ) * (1 + |v|) ^ m * Real.exp (6 * |v|) *
        ‖χ.gammaFactor (AFEWeight.criticalPoint u)‖ := by
    have harg : AFEWeight.criticalPoint u + AFEWeight.line (2 * (m : ℝ)) v =
        1 / 2 + I * u + ((2 * m : ℕ) : ℂ) + I * v := by
      dsimp [AFEWeight.criticalPoint, AFEWeight.line]
      push_cast
      ring
    rw [harg, Real.rpow_natCast]
    exact hshift q χ u v
  have h := norm_weight_le_of_pair_shift χ j hj t hy hc (by positivity : 0 ≤ C ^ (2 * j))
    (2 * j * m) (pair_shift_of_gamma_shift χ j m t hC.le hb)
  have he : (m : ℝ) * ((2 * j : ℕ) : ℝ) = ((2 * j * m : ℕ) : ℝ) := by push_cast; ring
  simpa only [he, Real.rpow_natCast] using h

/-- The small positive line has the exact height exponent jδ. -/
theorem exists_weight_small_line (j : ℕ) (hj : 1 ≤ j) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (t y : ℝ), 0 < y →
      ‖weight χ j t y‖ ≤ C * (1 + |t|) ^ ((j : ℝ) * δ) * y ^ (-δ) := by
  obtain ⟨C, hC, hshift⟩ := GammaFactorShift.exists_gammaFactor_small_shift
  refine ⟨(2 * Real.pi)⁻¹ * (C ^ (2 * j) * Real.exp (2 * (j : ℝ) * δ ^ 2) / δ) *
    (|∫ v : ℝ, envelope j 0 v| + 1), by positivity, ?_⟩
  intro q χ t y hy
  have hb (u v : ℝ) : ‖χ.gammaFactor (AFEWeight.criticalPoint u + AFEWeight.line δ v)‖ ≤
      C * (1 + |u|) ^ (δ / 2) * (1 + |v|) ^ 0 * Real.exp (6 * |v|) *
        ‖χ.gammaFactor (AFEWeight.criticalPoint u)‖ := by
    have harg : AFEWeight.criticalPoint u + AFEWeight.line δ v = 1 / 2 + I * u + (δ : ℂ) + I * v := by
      dsimp [AFEWeight.criticalPoint, AFEWeight.line]
      ring
    rw [harg, pow_zero, mul_one]
    exact hshift q χ δ u v hδ.le hδ'
  have h := norm_weight_le_of_pair_shift χ j hj t hy hδ (by positivity : 0 ≤ C ^ (2 * j))
    (2 * j * 0) (pair_shift_of_gamma_shift χ j 0 t hC.le hb)
  have he : δ / 2 * ((2 * j : ℕ) : ℝ) = (j : ℝ) * δ := by push_cast; ring
  simpa only [he, mul_zero] using h

local notation "conj" => starRingEnd ℂ

theorem criticalPoint_conj (t : ℝ) : conj (AFEWeight.criticalPoint t) = AFEWeight.criticalPoint (-t) := by
  simp [AFEWeight.criticalPoint, map_add, map_mul, map_ofNat]

theorem pairRatio_conj {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (z : ℂ) :
    pairRatio χ t (conj z) = conj (pairRatio χ t z) := by
  simp only [pairRatio, map_mul, map_div₀, ← gammaFactor_conj, map_add, criticalPoint_conj, neg_neg]
  exact mul_comm _ _

/-- Conjugation preserves the paired integrand when the Mellin variable y is positive. -/
theorem integrand_conj {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (t : ℝ)
    {y : ℝ} (hy : 0 < y) (z : ℂ) :
    integrand χ j t y (conj z) = conj (integrand χ j t y z) := by
  have hpow : (y : ℂ) ^ (-conj z) = conj ((y : ℂ) ^ (-z)) := by
    simpa only [conj_ofReal, map_neg, conj_conj] using
      (Complex.conj_cpow (y : ℂ) (-conj z)
        (by rw [Complex.arg_ofReal_of_nonneg hy.le]; exact Real.pi_ne_zero.symm))
  rw [integrand, integrand, hpow, pairRatio_conj]
  simp only [map_div₀, map_mul, map_pow, ← Complex.exp_conj, map_natCast]

theorem line_conj (c v : ℝ) : conj (AFEWeight.line c v) = AFEWeight.line c (-v) := by
  simp [AFEWeight.line]

/-- The defining vertical integral is fixed by complex conjugation. -/
theorem weight_conj {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (t : ℝ)
    {y : ℝ} (hy : 0 < y) : conj (weight χ j t y) = weight χ j t y := by
  unfold weight VerticalContour.verticalIntegral
  rw [map_mul, conj_ofReal, ← integral_conj]
  congr 1
  change (∫ v : ℝ, conj (integrand χ j t y (AFEWeight.line 2 v))) =
    ∫ v : ℝ, integrand χ j t y (AFEWeight.line 2 v)
  calc
    _ = ∫ v : ℝ, integrand χ j t y (AFEWeight.line 2 (-v)) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun v => by
        change conj (integrand χ j t y (AFEWeight.line 2 v)) =
          integrand χ j t y (AFEWeight.line 2 (-v))
        rw [← integrand_conj χ j t hy, line_conj]
    _ = _ := integral_neg_eq_self (fun v : ℝ => integrand χ j t y (AFEWeight.line 2 v)) volume

/-- The paired Mellin weight is real-valued for all real t and positive y. -/
theorem weight_im_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (t : ℝ)
    {y : ℝ} (hy : 0 < y) : (weight χ j t y).im = 0 :=
  Complex.conj_eq_iff_im.mp (weight_conj χ j t hy)

end DirichletWeylBound.GL2AFEWeight
