module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GammaFactorShift
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompletedKernelGrowth

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.AFEWeight

open Complex MeasureTheory Filter Set
open scoped Topology

noncomputable def criticalPoint (t : ℝ) : ℂ := 1 / 2 + I * t
noncomputable def line (c v : ℝ) : ℂ := (c : ℂ) + (v : ℂ) * I

/-- The genuine Gaussian Mellin integrand built from the character's gamma factor. -/
noncomputable def integrand {q : ℕ} (χ : DirichletCharacter ℂ q) (t x : ℝ) (z : ℂ) : ℂ :=
  (x : ℂ) ^ (-z) * (χ.gammaFactor (criticalPoint t + z) / χ.gammaFactor (criticalPoint t)) *
    Complex.exp (z ^ 2) / z

/-- The GL1 Gaussian Mellin weight, initially integrated on the line of real part two. -/
noncomputable def weight {q : ℕ} (χ : DirichletCharacter ℂ q) (t x : ℝ) : ℂ :=
  (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * VerticalContour.verticalIntegral (integrand χ t x) 2

/-- Polynomial times the shifted Gaussian majorizes each of the quantitative line integrals. -/
noncomputable def envelope (m : ℕ) (v : ℝ) : ℝ :=
  (1 + |v|) ^ m * Real.exp (6 * |v| - v ^ 2)

theorem envelope_nonneg (m : ℕ) (v : ℝ) : 0 ≤ envelope m v := by
  unfold envelope
  positivity

theorem envelope_le_gaussian (m : ℕ) (v : ℝ) :
    envelope m v ≤ Real.exp (((m : ℝ) + 6) ^ 2 / 2) * Real.exp (-(1 / 2 : ℝ) * v ^ 2) := by
  have hp : (1 + |v|) ^ m ≤ Real.exp ((m : ℝ) * |v|) := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + |v|)
      (by simpa [add_comm] using Real.add_one_le_exp |v|) m
    simpa only [← Real.exp_nat_mul] using h
  have he : (m : ℝ) * |v| + (6 * |v| - v ^ 2) ≤
      ((m : ℝ) + 6) ^ 2 / 2 - (1 / 2 : ℝ) * v ^ 2 := by
    nlinarith [sq_nonneg (|v| - ((m : ℝ) + 6)), sq_abs v]
  calc
    envelope m v ≤ Real.exp ((m : ℝ) * |v|) * Real.exp (6 * |v| - v ^ 2) :=
      mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
    _ = Real.exp ((m : ℝ) * |v| + (6 * |v| - v ^ 2)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (((m : ℝ) + 6) ^ 2 / 2 - (1 / 2 : ℝ) * v ^ 2) := Real.exp_le_exp.mpr he
    _ = _ := by simp only [Real.exp_sub, neg_mul, Real.exp_neg, div_eq_mul_inv]

theorem integrable_envelope (m : ℕ) : Integrable (envelope m) := by
  apply ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
    (Real.exp (((m : ℝ) + 6) ^ 2 / 2))).mono'
    (by apply Continuous.aestronglyMeasurable; unfold envelope; fun_prop)
  exact Eventually.of_forall fun v => by
    rw [Real.norm_of_nonneg (envelope_nonneg m v)]
    exact envelope_le_gaussian m v

theorem envelope_tendsto (m : ℕ) : Tendsto (envelope m) (cocompact ℝ) (𝓝 0) := by
  have h := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact
    (by norm_num : (0 : ℝ) < 1 / 2) 0
  simp only [Real.rpow_zero, one_mul] at h
  apply squeeze_zero (envelope_nonneg m) (envelope_le_gaussian m)
  simpa using h.const_mul (Real.exp (((m : ℝ) + 6) ^ 2 / 2))

theorem differentiableAt_GammaReal {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ Gammaℝ s := by
  have hgam : DifferentiableAt ℂ Gamma (s / 2) := by
    apply Complex.differentiableAt_Gamma
    intro n heq
    have hre := congrArg Complex.re heq
    simp only [div_ofNat_re, neg_re, natCast_re] at hre
    have := Nat.cast_nonneg (α := ℝ) n
    linarith
  exact (((differentiableAt_id.neg).div_const (2 : ℂ)).const_cpow
    (Or.inl (by exact_mod_cast Real.pi_ne_zero))).mul
      (hgam.comp s (differentiableAt_id.div_const (2 : ℂ)))

theorem differentiableAt_gammaFactor {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 0 < s.re) : DifferentiableAt ℂ χ.gammaFactor s := by
  classical
  unfold DirichletCharacter.gammaFactor
  split_ifs
  · exact differentiableAt_GammaReal hs
  · exact (differentiableAt_GammaReal (s := s + 1) (by simpa using (add_pos hs zero_lt_one))).comp s
      (differentiableAt_id.add_const 1)

theorem gammaFactor_critical_ne_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) :
    χ.gammaFactor (criticalPoint t) ≠ 0 :=
  gammaFactor_ne_zero_of_re_pos χ (by simp [criticalPoint])

theorem differentiableAt_integrand {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)
    {x : ℝ} (hx : 0 < x) {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (integrand χ t x) z := by
  have hz0 : z ≠ 0 := by intro heq; simp [heq] at hz
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hg := (differentiableAt_gammaFactor χ (s := criticalPoint t + z)
    (by simp only [criticalPoint, add_re, div_ofNat_re, one_re, mul_re, I_re, I_im, ofReal_re, ofReal_im]; linarith)).comp z
      (differentiableAt_const (criticalPoint t) |>.add differentiableAt_id)
  exact ((((differentiableAt_id.neg).const_cpow (Or.inl hx0)).mul
    (hg.div_const _)).mul (differentiableAt_id.pow 2).cexp).div differentiableAt_id hz0

theorem holomorphic_integrand {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)
    {x : ℝ} (hx : 0 < x) : DifferentiableOn ℂ (integrand χ t x) {z | 0 < z.re} :=
  fun _ hz => (differentiableAt_integrand χ t hx hz).differentiableWithinAt

theorem continuous_line_integrand {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)
    {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    Continuous (fun v : ℝ => integrand χ t x (line c v)) := by
  apply (holomorphic_integrand χ t hx).continuousOn.comp_continuous (by unfold line; fun_prop)
  intro v
  simpa [line] using hc

theorem norm_integrand {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)
    {x : ℝ} (hx : 0 < x) (c v : ℝ) :
    ‖integrand χ t x (line c v)‖ =
      x ^ (-c) * (‖χ.gammaFactor (criticalPoint t + line c v)‖ /
        ‖χ.gammaFactor (criticalPoint t)‖) * Real.exp (c ^ 2 - v ^ 2) / ‖line c v‖ := by
  rw [integrand, norm_div, norm_mul, norm_mul, norm_div,
    Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.norm_exp]
  congr 2
  · simp [line]
  · congr 1
    simp [line, pow_two]

theorem realPart_le_norm_line (c v : ℝ) : c ≤ ‖line c v‖ := by
  simpa [line] using Complex.re_le_norm (line c v)

theorem norm_integrand_le_of_gamma_bound {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)
    {x c B : ℝ} (hx : 0 < x) (hc : 0 < c) (hB : 0 ≤ B) (v : ℝ)
    (hgamma : ‖χ.gammaFactor (criticalPoint t + line c v)‖ ≤
      B * ‖χ.gammaFactor (criticalPoint t)‖) :
    ‖integrand χ t x (line c v)‖ ≤ x ^ (-c) * B * Real.exp (c ^ 2) * Real.exp (-v ^ 2) / c := by
  have hden : 0 < ‖χ.gammaFactor (criticalPoint t)‖ := norm_pos_iff.mpr (gammaFactor_critical_ne_zero χ t)
  have hratio := (div_le_iff₀ hden).mpr hgamma
  rw [norm_integrand χ t hx]
  calc
    _ ≤ (x ^ (-c) * B * Real.exp (c ^ 2 - v ^ 2)) / ‖line c v‖ :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio (Real.rpow_nonneg hx.le _))
          (Real.exp_pos _).le) (norm_nonneg _)
    _ ≤ (x ^ (-c) * B * Real.exp (c ^ 2 - v ^ 2)) / c :=
      div_le_div_of_nonneg_left (by positivity) hc (realPart_le_norm_line c v)
    _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; ring

/-- A fixed positive strip has a Gaussian majorant for the actual Mellin integrand. -/
theorem exists_strip_majorant {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)
    {x a b : ℝ} (hx : 0 < x) (ha : 0 < a) (hab : a ≤ b) :
    ∃ A : ℝ, 0 < A ∧ ∀ c ∈ Icc a b, ∀ v : ℝ,
      ‖integrand χ t x (line c v)‖ ≤ A * Real.exp (-v ^ 2) := by
  obtain ⟨K, hK, hgamma⟩ := CompletedKernelGrowth.exists_gammaFactor_bound (b + 1) (by linarith)
  have hc : ContinuousOn (fun c : ℝ => x ^ (-c) * Real.exp (c ^ 2) / c) (Icc a b) := by
    apply ContinuousOn.div
      (((Real.continuous_const_rpow hx.ne').comp continuous_neg).mul
        ((continuous_pow 2).rexp)).continuousOn continuousOn_id
    intro c hc
    exact ne_of_gt (ha.trans_le hc.1)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hden : 0 < ‖χ.gammaFactor (criticalPoint t)‖ := norm_pos_iff.mpr (gammaFactor_critical_ne_zero χ t)
  refine ⟨(|M| + 1) * (K / ‖χ.gammaFactor (criticalPoint t)‖), by positivity, ?_⟩
  intro c hc v
  have hc0 : 0 < c := ha.trans_le hc.1
  have hg : ‖χ.gammaFactor (criticalPoint t + line c v)‖ ≤ K :=
    hgamma χ _ (by simp [criticalPoint, line]; linarith)
      (by simp [criticalPoint, line]; linarith [hc.2])
  have h := norm_integrand_le_of_gamma_bound χ t hx hc0
    (B := K / ‖χ.gammaFactor (criticalPoint t)‖) (by positivity) v
    (by simpa only [div_mul_cancel₀ _ hden.ne'] using hg)
  have hf : x ^ (-c) * Real.exp (c ^ 2) / c ≤ |M| + 1 := by
    calc
      _ ≤ ‖x ^ (-c) * Real.exp (c ^ 2) / c‖ := le_abs_self _
      _ ≤ M := hM c hc
      _ ≤ |M| + 1 := by linarith [le_abs_self M]
  calc
    _ ≤ x ^ (-c) * (K / ‖χ.gammaFactor (criticalPoint t)‖) *
        Real.exp (c ^ 2) * Real.exp (-v ^ 2) / c := h
    _ = (x ^ (-c) * Real.exp (c ^ 2) / c) *
        (K / ‖χ.gammaFactor (criticalPoint t)‖) * Real.exp (-v ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hf (by positivity)) (Real.exp_pos _).le

/-- Absolute integrability holds on every positive line. -/
theorem integrable_line {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)
    {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    Integrable (fun v : ℝ => integrand χ t x (line c v)) := by
  obtain ⟨A, hA, hbound⟩ := exists_strip_majorant χ t hx hc le_rfl
  have hg : Integrable (fun v : ℝ => Real.exp (-v ^ 2)) := by
    simpa using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
  apply (hg.const_mul A).mono' (continuous_line_integrand χ t hx hc).aestronglyMeasurable
  exact Eventually.of_forall (hbound c ⟨le_rfl, le_rfl⟩)

/-- Every two positive Mellin lines give the same actual integral. -/
theorem positive_line_independent {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)
    {x a b : ℝ} (hx : 0 < x) (ha : 0 < a) (hb : 0 < b) :
    VerticalContour.verticalIntegral (integrand χ t x) a =
      VerticalContour.verticalIntegral (integrand χ t x) b := by
  suffices h : ∀ a b : ℝ, 0 < a → a ≤ b →
      VerticalContour.verticalIntegral (integrand χ t x) a =
        VerticalContour.verticalIntegral (integrand χ t x) b by
    rcases le_total a b with hab | hba
    · exact h a b ha hab
    · exact (h b a hb hba).symm
  intro a b ha hab
  obtain ⟨A, hA, hbound⟩ := exists_strip_majorant χ t hx ha hab
  have hg : Integrable (fun v : ℝ => A * Real.exp (-v ^ 2)) := by
    apply Integrable.const_mul
    simpa using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
  have ht : Tendsto (fun v : ℝ => A * Real.exp (-v ^ 2)) (cocompact ℝ) (𝓝 0) := by
    have h := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (by norm_num : (0 : ℝ) < 1) 0
    simp only [Real.rpow_zero, one_mul, neg_one_mul] at h
    simpa using h.const_mul A
  apply VerticalContour.vertical_integral_eq_of_majorant _ a b ?_ _ hg ?_
    (ht.mono_left atTop_le_cocompact) (ht.mono_left atBot_le_cocompact)
  · apply (holomorphic_integrand χ t hx).mono
    intro z hz
    change z.re ∈ Set.uIcc a b at hz
    rw [uIcc_of_le hab] at hz
    exact ha.trans_le hz.1
  · intro c hc v
    rw [uIcc_of_le hab] at hc
    exact hbound c hc v

theorem weight_eq_line {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)
    {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    weight χ t x = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
      VerticalContour.verticalIntegral (integrand χ t x) c := by
  rw [weight, positive_line_independent χ t hx (by norm_num : (0 : ℝ) < 2) hc]

/-- Integrating an envelope bound along any positive line bounds the defining weight. -/
theorem norm_weight_le_of_line_bound {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)
    {x c A : ℝ} (hx : 0 < x) (hc : 0 < c) (m : ℕ)
    (hbound : ∀ v : ℝ, ‖integrand χ t x (line c v)‖ ≤ A * envelope m v) :
    ‖weight χ t x‖ ≤ (2 * Real.pi)⁻¹ * A * (∫ v : ℝ, envelope m v) := by
  have hint : ‖VerticalContour.verticalIntegral (integrand χ t x) c‖ ≤
      A * (∫ v : ℝ, envelope m v) := by
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le ((integrable_envelope m).const_mul A)
      (Eventually.of_forall hbound)
  rw [weight_eq_line χ t hx hc, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹)]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hint
    (show 0 ≤ (2 * Real.pi)⁻¹ by positivity)

/-- Convert a uniform gamma-factor shift estimate into a quantitative Mellin weight estimate. -/
theorem norm_weight_le_of_gamma_shift {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)
    {x c C μ : ℝ} (hx : 0 < x) (hc : 0 < c) (hC : 0 ≤ C) (m : ℕ)
    (hgamma : ∀ v : ℝ, ‖χ.gammaFactor (criticalPoint t + line c v)‖ ≤
      C * (1 + |t|) ^ μ * (1 + |v|) ^ m * Real.exp (6 * |v|) *
        ‖χ.gammaFactor (criticalPoint t)‖) :
    ‖weight χ t x‖ ≤
      ((2 * Real.pi)⁻¹ * (C * Real.exp (c ^ 2) / c) *
        (|∫ v : ℝ, envelope m v| + 1)) * (1 + |t|) ^ μ * x ^ (-c) := by
  let A : ℝ := x ^ (-c) * C * (1 + |t|) ^ μ * Real.exp (c ^ 2) / c
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hb (v : ℝ) : ‖integrand χ t x (line c v)‖ ≤ A * envelope m v := by
    have h := norm_integrand_le_of_gamma_bound χ t hx hc
      (B := C * (1 + |t|) ^ μ * (1 + |v|) ^ m * Real.exp (6 * |v|))
      (by positivity) v (hgamma v)
    calc
      _ ≤ x ^ (-c) * (C * (1 + |t|) ^ μ * (1 + |v|) ^ m * Real.exp (6 * |v|)) *
          Real.exp (c ^ 2) * Real.exp (-v ^ 2) / c := h
      _ = A * envelope m v := by
        dsimp [A, envelope]
        rw [sub_eq_add_neg, Real.exp_add]
        ring
  calc
    _ ≤ (2 * Real.pi)⁻¹ * A * (∫ v : ℝ, envelope m v) :=
      norm_weight_le_of_line_bound χ t hx hc m hb
    _ ≤ (2 * Real.pi)⁻¹ * A * (|∫ v : ℝ, envelope m v| + 1) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [le_abs_self (∫ v : ℝ, envelope m v)]
    _ = _ := by dsimp [A]; ring

/-- Arbitrary polynomial decay of the actual Gaussian Mellin weight, uniform in the character. -/
theorem exists_weight_decay (m : ℕ) (hm : 1 ≤ m) : ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (t x : ℝ), 0 < x →
      ‖weight χ t x‖ ≤ C * (1 + |t|) ^ m * x ^ (-(2 * (m : ℝ))) := by
  obtain ⟨C, hC, hshift⟩ := GammaFactorShift.exists_gammaFactor_integer_shift m
  have hc : 0 < 2 * (m : ℝ) := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  refine ⟨(2 * Real.pi)⁻¹ * (C * Real.exp ((2 * (m : ℝ)) ^ 2) / (2 * (m : ℝ))) *
    (|∫ v : ℝ, envelope m v| + 1), by positivity, ?_⟩
  intro q χ t x hx
  have hb (v : ℝ) : ‖χ.gammaFactor (criticalPoint t + line (2 * (m : ℝ)) v)‖ ≤
      C * (1 + |t|) ^ (m : ℝ) * (1 + |v|) ^ m * Real.exp (6 * |v|) *
        ‖χ.gammaFactor (criticalPoint t)‖ := by
    have harg : criticalPoint t + line (2 * (m : ℝ)) v =
        1 / 2 + I * t + ((2 * m : ℕ) : ℂ) + I * v := by
      dsimp [criticalPoint, line]
      push_cast
      ring
    rw [harg, Real.rpow_natCast]
    exact hshift q χ t v
  simpa only [Real.rpow_natCast] using
    norm_weight_le_of_gamma_shift χ t hx hc hC.le m hb

/-- The small positive line gives the sharp half-shift height exponent. -/
theorem exists_weight_small_line (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (t x : ℝ), 0 < x →
      ‖weight χ t x‖ ≤ C * (1 + |t|) ^ (δ / 2) * x ^ (-δ) := by
  obtain ⟨C, hC, hshift⟩ := GammaFactorShift.exists_gammaFactor_small_shift
  refine ⟨(2 * Real.pi)⁻¹ * (C * Real.exp (δ ^ 2) / δ) *
    (|∫ v : ℝ, envelope 0 v| + 1), by positivity, ?_⟩
  intro q χ t x hx
  apply norm_weight_le_of_gamma_shift χ t hx hδ hC.le 0
  intro v
  have harg : criticalPoint t + line δ v = 1 / 2 + I * t + (δ : ℂ) + I * v := by
    dsimp [criticalPoint, line]
    ring
  rw [harg, pow_zero, mul_one]
  exact hshift q χ δ t v hδ.le hδ'

end DirichletWeylBound.AFEWeight
