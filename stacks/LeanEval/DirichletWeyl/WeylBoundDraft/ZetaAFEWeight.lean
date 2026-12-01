module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AFEWeight
public import LeanEval.DirichletWeyl.WeylBoundDraft.ZetaAFEKernel

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.ZetaAFEWeight

open Complex MeasureTheory Filter Set
open scoped Topology

noncomputable def poleKiller (t : ℝ) (z : ℂ) : ℂ :=
  (1 - z ^ 2 / (CompletedKernel.centralPoint t) ^ 2) *
    (1 - z ^ 2 / (1 - CompletedKernel.centralPoint t) ^ 2)

noncomputable def integrand (t x : ℝ) (z : ℂ) : ℂ :=
  poleKiller t z * AFEWeight.integrand (1 : DirichletCharacter ℂ 1) t x z

noncomputable def weight (t x : ℝ) : ℂ :=
  (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * VerticalContour.verticalIntegral (integrand t x) 2

noncomputable def lineConstant (c : ℝ) : ℝ := (1 + 4 * (1 + |c|) ^ 2) ^ 2

theorem lineConstant_pos (c : ℝ) : 0 < lineConstant c := by
  unfold lineConstant
  positivity

theorem differentiable_poleKiller (t : ℝ) : Differentiable ℂ (poleKiller t) := by
  unfold poleKiller
  fun_prop

theorem norm_one_sub_sq_div_le {w z : ℂ} (hw : (1 / 2 : ℝ) ≤ ‖w‖) :
    ‖1 - z ^ 2 / w ^ 2‖ ≤ 1 + 4 * ‖z‖ ^ 2 := by
  have hw2 : (1 / 4 : ℝ) ≤ ‖w‖ ^ 2 := by nlinarith
  have hp : 0 < ‖w‖ ^ 2 := by linarith
  have hdiv : ‖z‖ ^ 2 / ‖w‖ ^ 2 ≤ 4 * ‖z‖ ^ 2 := by
    apply (div_le_iff₀ hp).mpr
    nlinarith [mul_nonneg (sq_nonneg ‖z‖) (sub_nonneg.mpr hw2)]
  calc
    _ ≤ ‖(1 : ℂ)‖ + ‖z ^ 2 / w ^ 2‖ := norm_sub_le _ _
    _ = 1 + ‖z‖ ^ 2 / ‖w‖ ^ 2 := by simp only [norm_one, norm_div, norm_pow]
    _ ≤ _ := by linarith

theorem norm_poleKiller_le (t : ℝ) (z : ℂ) :
    ‖poleKiller t z‖ ≤ (1 + 4 * ‖z‖ ^ 2) ^ 2 := by
  have hs : (1 / 2 : ℝ) ≤ ‖CompletedKernel.centralPoint t‖ := by
    simpa [CompletedKernel.centralPoint] using Complex.re_le_norm (CompletedKernel.centralPoint t)
  have hs' : (1 / 2 : ℝ) ≤ ‖1 - CompletedKernel.centralPoint t‖ := by
    have h := Complex.re_le_norm (1 - CompletedKernel.centralPoint t)
    norm_num [CompletedKernel.centralPoint] at h ⊢
    linarith
  rw [poleKiller, norm_mul]
  have h := mul_le_mul (norm_one_sub_sq_div_le (z := z) hs)
    (norm_one_sub_sq_div_le (z := z) hs') (norm_nonneg _) (by positivity)
  simpa only [pow_two] using h

theorem norm_poleKiller_line_le (t c v : ℝ) :
    ‖poleKiller t (AFEWeight.line c v)‖ ≤ lineConstant c * (1 + |v|) ^ 4 := by
  have hz : ‖AFEWeight.line c v‖ ≤ (1 + |c|) * (1 + |v|) := by
    calc
      _ ≤ |c| + |v| := by
        simpa [AFEWeight.line] using (norm_add_le (c : ℂ) ((v : ℂ) * I))
      _ ≤ _ := by nlinarith [abs_nonneg c, abs_nonneg v, mul_nonneg (abs_nonneg c) (abs_nonneg v)]
  have hz2 : ‖AFEWeight.line c v‖ ^ 2 ≤ (1 + |c|) ^ 2 * (1 + |v|) ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hz 2
  have hpoly : 1 + 4 * ‖AFEWeight.line c v‖ ^ 2 ≤
      (1 + 4 * (1 + |c|) ^ 2) * (1 + |v|) ^ 2 := by
    nlinarith [abs_nonneg v, sq_nonneg |v|]
  calc
    _ ≤ (1 + 4 * ‖AFEWeight.line c v‖ ^ 2) ^ 2 := norm_poleKiller_le _ _
    _ ≤ ((1 + 4 * (1 + |c|) ^ 2) * (1 + |v|) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hpoly 2
    _ = _ := by unfold lineConstant; ring

theorem differentiableAt_integrand (t : ℝ) {x : ℝ} (hx : 0 < x)
    {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ (integrand t x) z :=
  ((differentiable_poleKiller t).differentiableAt).mul
    (AFEWeight.differentiableAt_integrand (1 : DirichletCharacter ℂ 1) t hx hz)

theorem holomorphic_integrand (t : ℝ) {x : ℝ} (hx : 0 < x) :
    DifferentiableOn ℂ (integrand t x) {z | 0 < z.re} :=
  fun _ hz => (differentiableAt_integrand t hx hz).differentiableWithinAt

theorem continuous_line_integrand (t : ℝ) {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    Continuous (fun v : ℝ => integrand t x (AFEWeight.line c v)) := by
  apply (holomorphic_integrand t hx).continuousOn.comp_continuous (by unfold AFEWeight.line; fun_prop)
  intro v
  simpa [AFEWeight.line] using hc

/-- The pole-cancelling polynomial only costs four powers of vertical height. -/
theorem exists_strip_majorant (t : ℝ) {x a b : ℝ} (hx : 0 < x)
    (ha : 0 < a) (hab : a ≤ b) :
    ∃ A : ℝ, 0 < A ∧ ∀ c ∈ Icc a b, ∀ v : ℝ,
      ‖integrand t x (AFEWeight.line c v)‖ ≤ A * AFEWeight.envelope 4 v := by
  obtain ⟨A, hA, hbound⟩ := AFEWeight.exists_strip_majorant
    (1 : DirichletCharacter ℂ 1) t hx ha hab
  refine ⟨lineConstant b * A, mul_pos (lineConstant_pos b) hA, ?_⟩
  intro c hc v
  have hc0 : 0 ≤ c := le_of_lt (ha.trans_le hc.1)
  have hb0 : 0 ≤ b := hc0.trans hc.2
  have hK : lineConstant c ≤ lineConstant b := by
    unfold lineConstant
    rw [abs_of_nonneg hc0, abs_of_nonneg hb0]
    gcongr
    exact hc.2
  have hKc := (lineConstant_pos c).le
  have hKb := (lineConstant_pos b).le
  have he : Real.exp (-v ^ 2) ≤ Real.exp (6 * |v| - v ^ 2) := by
    apply Real.exp_le_exp.mpr
    linarith [abs_nonneg v]
  calc
    _ = ‖poleKiller t (AFEWeight.line c v)‖ *
        ‖AFEWeight.integrand (1 : DirichletCharacter ℂ 1) t x (AFEWeight.line c v)‖ := norm_mul _ _
    _ ≤ (lineConstant c * (1 + |v|) ^ 4) * (A * Real.exp (-v ^ 2)) :=
      mul_le_mul (norm_poleKiller_line_le t c v) (hbound c hc v) (norm_nonneg _) (by positivity)
    _ ≤ (lineConstant b * (1 + |v|) ^ 4) * (A * Real.exp (6 * |v| - v ^ 2)) := by
      gcongr
    _ = _ := by unfold AFEWeight.envelope; ring

theorem integrable_line (t : ℝ) {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    Integrable (fun v : ℝ => integrand t x (AFEWeight.line c v)) := by
  obtain ⟨A, hA, hbound⟩ := exists_strip_majorant t hx hc le_rfl
  apply ((AFEWeight.integrable_envelope 4).const_mul A).mono'
    (continuous_line_integrand t hx hc).aestronglyMeasurable
  exact Eventually.of_forall (hbound c ⟨le_rfl, le_rfl⟩)

theorem positive_line_independent (t : ℝ) {x a b : ℝ} (hx : 0 < x)
    (ha : 0 < a) (hb : 0 < b) :
    VerticalContour.verticalIntegral (integrand t x) a =
      VerticalContour.verticalIntegral (integrand t x) b := by
  suffices h : ∀ a b : ℝ, 0 < a → a ≤ b →
      VerticalContour.verticalIntegral (integrand t x) a =
        VerticalContour.verticalIntegral (integrand t x) b by
    rcases le_total a b with hab | hba
    · exact h a b ha hab
    · exact (h b a hb hba).symm
  intro a b ha hab
  obtain ⟨A, hA, hbound⟩ := exists_strip_majorant t hx ha hab
  have ht : Tendsto (fun v : ℝ => A * AFEWeight.envelope 4 v) (cocompact ℝ) (𝓝 0) := by
    simpa using (AFEWeight.envelope_tendsto 4).const_mul A
  apply VerticalContour.vertical_integral_eq_of_majorant _ a b ?_ _
    ((AFEWeight.integrable_envelope 4).const_mul A) ?_
    (ht.mono_left atTop_le_cocompact) (ht.mono_left atBot_le_cocompact)
  · apply (holomorphic_integrand t hx).mono
    intro z hz
    change z.re ∈ Set.uIcc a b at hz
    rw [uIcc_of_le hab] at hz
    exact ha.trans_le hz.1
  · intro c hc v
    rw [uIcc_of_le hab] at hc
    exact hbound c hc v

theorem weight_eq_line (t : ℝ) {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    weight t x = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
      VerticalContour.verticalIntegral (integrand t x) c := by
  rw [weight, positive_line_independent t hx (by norm_num : (0 : ℝ) < 2) hc]

/-- Integrating an envelope bound along any positive line bounds the defining weight. -/
theorem norm_weight_le_of_line_bound (t : ℝ)
    {x c A : ℝ} (hx : 0 < x) (hc : 0 < c) (m : ℕ)
    (hbound : ∀ v : ℝ, ‖integrand t x (AFEWeight.line c v)‖ ≤ A * AFEWeight.envelope m v) :
    ‖weight t x‖ ≤ (2 * Real.pi)⁻¹ * A * (∫ v : ℝ, AFEWeight.envelope m v) := by
  have hint : ‖VerticalContour.verticalIntegral (integrand t x) c‖ ≤
      A * (∫ v : ℝ, AFEWeight.envelope m v) := by
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le ((AFEWeight.integrable_envelope m).const_mul A)
      (Eventually.of_forall hbound)
  rw [weight_eq_line t hx hc, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹)]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hint
    (show 0 ≤ (2 * Real.pi)⁻¹ by positivity)

/-- Convert a uniform gamma-factor shift estimate into a quantitative Mellin weight estimate. -/
theorem norm_weight_le_of_gamma_shift (t : ℝ)
    {x c C μ : ℝ} (hx : 0 < x) (hc : 0 < c) (hC : 0 ≤ C) (m : ℕ)
    (hgamma : ∀ v : ℝ, ‖(1 : DirichletCharacter ℂ 1).gammaFactor (AFEWeight.criticalPoint t + AFEWeight.line c v)‖ ≤
      C * (1 + |t|) ^ μ * (1 + |v|) ^ m * Real.exp (6 * |v|) *
        ‖(1 : DirichletCharacter ℂ 1).gammaFactor (AFEWeight.criticalPoint t)‖) :
    ‖weight t x‖ ≤
      ((2 * Real.pi)⁻¹ * (lineConstant c * C * Real.exp (c ^ 2) / c) *
        (|∫ v : ℝ, AFEWeight.envelope (m + 4) v| + 1)) * (1 + |t|) ^ μ * x ^ (-c) := by
  let A : ℝ := x ^ (-c) * lineConstant c * C * (1 + |t|) ^ μ * Real.exp (c ^ 2) / c
  have hK := (lineConstant_pos c).le
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hb (v : ℝ) : ‖integrand t x (AFEWeight.line c v)‖ ≤ A * AFEWeight.envelope (m + 4) v := by
    have h := AFEWeight.norm_integrand_le_of_gamma_bound (1 : DirichletCharacter ℂ 1) t hx hc
      (B := C * (1 + |t|) ^ μ * (1 + |v|) ^ m * Real.exp (6 * |v|))
      (by positivity) v (hgamma v)
    rw [integrand, norm_mul]
    calc
      _ ≤ (lineConstant c * (1 + |v|) ^ 4) * (x ^ (-c) * (C * (1 + |t|) ^ μ * (1 + |v|) ^ m * Real.exp (6 * |v|)) *
          Real.exp (c ^ 2) * Real.exp (-v ^ 2) / c) :=
        mul_le_mul (norm_poleKiller_line_le t c v) h (norm_nonneg _) (by positivity)
      _ = A * AFEWeight.envelope (m + 4) v := by
        dsimp [A, AFEWeight.envelope]
        rw [sub_eq_add_neg, Real.exp_add, pow_add]
        ring
  calc
    _ ≤ (2 * Real.pi)⁻¹ * A * (∫ v : ℝ, AFEWeight.envelope (m + 4) v) :=
      norm_weight_le_of_line_bound t hx hc (m + 4) hb
    _ ≤ (2 * Real.pi)⁻¹ * A * (|∫ v : ℝ, AFEWeight.envelope (m + 4) v| + 1) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [le_abs_self (∫ v : ℝ, AFEWeight.envelope (m + 4) v)]
    _ = _ := by dsimp [A]; ring

/-- Arbitrary polynomial decay of the actual pole-cancelled zeta Mellin weight. -/
theorem exists_weight_decay (m : ℕ) (hm : 1 ≤ m) : ∃ C : ℝ, 0 < C ∧
    ∀ (t x : ℝ), 0 < x →
      ‖weight t x‖ ≤ C * (1 + |t|) ^ m * x ^ (-(2 * (m : ℝ))) := by
  obtain ⟨C, hC, hshift⟩ := GammaFactorShift.exists_gammaFactor_integer_shift m
  have hc : 0 < 2 * (m : ℝ) := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  refine ⟨(2 * Real.pi)⁻¹ * (lineConstant (2 * (m : ℝ)) * C * Real.exp ((2 * (m : ℝ)) ^ 2) / (2 * (m : ℝ))) *
    (|∫ v : ℝ, AFEWeight.envelope (m + 4) v| + 1), by
      have := lineConstant_pos (2 * (m : ℝ)); positivity, ?_⟩
  intro t x hx
  have hb (v : ℝ) : ‖(1 : DirichletCharacter ℂ 1).gammaFactor (AFEWeight.criticalPoint t + AFEWeight.line (2 * (m : ℝ)) v)‖ ≤
      C * (1 + |t|) ^ (m : ℝ) * (1 + |v|) ^ m * Real.exp (6 * |v|) *
        ‖(1 : DirichletCharacter ℂ 1).gammaFactor (AFEWeight.criticalPoint t)‖ := by
    have harg : AFEWeight.criticalPoint t + AFEWeight.line (2 * (m : ℝ)) v =
        1 / 2 + I * t + ((2 * m : ℕ) : ℂ) + I * v := by
      dsimp [AFEWeight.criticalPoint, AFEWeight.line]
      push_cast
      ring
    rw [harg, Real.rpow_natCast]
    exact hshift 1 (1 : DirichletCharacter ℂ 1) t v
  simpa only [Real.rpow_natCast] using
    norm_weight_le_of_gamma_shift t hx hc hC.le m hb

/-- The small positive line gives the sharp half-shift height exponent. -/
theorem exists_weight_small_line (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t x : ℝ), 0 < x →
      ‖weight t x‖ ≤ C * (1 + |t|) ^ (δ / 2) * x ^ (-δ) := by
  obtain ⟨C, hC, hshift⟩ := GammaFactorShift.exists_gammaFactor_small_shift
  refine ⟨(2 * Real.pi)⁻¹ * (lineConstant δ * C * Real.exp (δ ^ 2) / δ) *
    (|∫ v : ℝ, AFEWeight.envelope (0 + 4) v| + 1), by
      have := lineConstant_pos δ; positivity, ?_⟩
  intro t x hx
  apply norm_weight_le_of_gamma_shift t hx hδ hC.le 0
  intro v
  have harg : AFEWeight.criticalPoint t + AFEWeight.line δ v = 1 / 2 + I * t + (δ : ℂ) + I * v := by
    dsimp [AFEWeight.criticalPoint, AFEWeight.line]
    ring
  rw [harg, pow_zero, mul_one]
  exact hshift 1 (1 : DirichletCharacter ℂ 1) δ t v hδ.le hδ'

/-- The principal character modulo one selects the real Gamma factor. -/
theorem principal_gammaFactor (s : ℂ) :
    (1 : DirichletCharacter ℂ 1).gammaFactor s = Gammaℝ s := by
  have heven : (1 : DirichletCharacter ℂ 1).Even := by
    change (1 : DirichletCharacter ℂ 1) (-1) = 1
    rw [show (-1 : ZMod 1) = 1 from Subsingleton.elim _ _]
    exact map_one _
  simp only [DirichletCharacter.gammaFactor, ite_eq_left heven]

/-- Exact Mellin integrand, with the two zeta poles cancelled by an even polynomial. -/
theorem integrand_eq (t x : ℝ) (z : ℂ) :
    integrand t x z = (x : ℂ) ^ (-z) * poleKiller t z *
      (Gammaℝ (CompletedKernel.centralPoint t + z) / Gammaℝ (CompletedKernel.centralPoint t)) *
        exp (z ^ 2) / z := by
  rw [integrand, AFEWeight.integrand, principal_gammaFactor, principal_gammaFactor]
  change poleKiller t z * ((x : ℂ) ^ (-z) *
    (Gammaℝ (CompletedKernel.centralPoint t + z) / Gammaℝ (CompletedKernel.centralPoint t)) *
      exp (z ^ 2) / z) = _
  ring

/-- This is the exact integrand consumed by the zeta right contour piece. -/
theorem kernel_div_eq_integrand_mul_zeta (t : ℝ) (z : ℂ)
    (hz : 0 < (CompletedKernel.centralPoint t + z).re)
    (hz1 : CompletedKernel.centralPoint t + z ≠ 1) :
    ZetaAFEKernel.kernel t z / z =
      integrand t 1 z * riemannZeta (CompletedKernel.centralPoint t + z) := by
  rw [ZetaAFEKernel.kernel_right_expression t z hz hz1, integrand_eq]
  simp only [Complex.ofReal_one, Complex.one_cpow, one_mul, poleKiller]
  ring

/-- On any line to the right of the zeta pole, the contour piece has its Mellin form. -/
theorem rightPiece_eq_integral (t c : ℝ) (hc : 1 / 2 < c) :
    ZetaAFEKernel.rightPiece t c = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
      (∫ v : ℝ, integrand t 1 (AFEWeight.line c v) *
        riemannZeta (CompletedKernel.centralPoint t + AFEWeight.line c v)) := by
  have heq (v : ℝ) : ZetaAFEKernel.kernel t (AFEWeight.line c v) / AFEWeight.line c v =
      integrand t 1 (AFEWeight.line c v) *
        riemannZeta (CompletedKernel.centralPoint t + AFEWeight.line c v) := by
    apply kernel_div_eq_integrand_mul_zeta
    · simp [CompletedKernel.centralPoint, AFEWeight.line]
      linarith
    · intro h
      have hr := congrArg Complex.re h
      simp [CompletedKernel.centralPoint, AFEWeight.line] at hr
      linarith
  unfold ZetaAFEKernel.rightPiece VerticalContour.verticalIntegral
  have hi := integral_congr_ae (μ := volume) (Eventually.of_forall heq)
  change (∫ v : ℝ, ZetaAFEKernel.kernel t (AFEWeight.line c v) / AFEWeight.line c v) /
    (2 * Real.pi : ℂ) = _
  rw [hi]
  push_cast
  ring

end DirichletWeylBound.ZetaAFEWeight
