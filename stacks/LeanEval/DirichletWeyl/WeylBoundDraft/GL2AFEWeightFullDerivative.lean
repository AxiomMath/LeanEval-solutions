module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GL2AFEWeightDerivative
public import LeanEval.DirichletWeyl.WeylBoundDraft.GL2AFEWeightResidue
import Mathlib

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.GL2AFEWeightFullDerivative

open Complex MeasureTheory Filter Set VerticalContour
open GL2AFEWeightDerivative
open scoped Topology

noncomputable def scaledIntegrand {q : ℕ} (χ : DirichletCharacter ℂ q)
    (j k : ℕ) (t y : ℝ) (z : ℂ) : ℂ :=
  multiplier k z * GL2AFEWeight.integrand χ j t y z

noncomputable def scaledNumerator {q : ℕ} (χ : DirichletCharacter ℂ q)
    (j k : ℕ) (t y : ℝ) (z : ℂ) : ℂ :=
  multiplier k z * GL2AFEWeightResidue.numerator χ j t y z

theorem scaledIntegrand_eq {q : ℕ} (χ : DirichletCharacter ℂ q)
    (j k : ℕ) (t y : ℝ) :
    scaledIntegrand χ j k t y = fun z => scaledNumerator χ j k t y z / z := by
  funext z
  dsimp [scaledIntegrand, scaledNumerator]
  rw [GL2AFEWeightResidue.integrand_eq]
  ring

/-- This is an equality of complex integrands, not just their norms. -/
theorem normalized_integrand_eq {q : ℕ} (χ : DirichletCharacter ℂ q)
    (j k : ℕ) (t : ℝ) {y : ℝ} (hy : 0 < y) (z : ℂ) :
    (y : ℂ) ^ k * integrand χ j k t y z = scaledIntegrand χ j k t y z := by
  have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hp : (y : ℂ) ^ k * (y : ℂ) ^ (-z - (k : ℂ)) = (y : ℂ) ^ (-z) := by
    rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hy0]
    congr 1
    ring
  dsimp [integrand, scaledIntegrand]
  rw [base_integrand_factor χ j t y z]
  calc
    _ = multiplier k z * ((y : ℂ) ^ k * (y : ℂ) ^ (-z - (k : ℂ))) *
        GL2AFEWeight.integrand χ j t 1 z := by ring
    _ = _ := by rw [hp]; ring

theorem normalized_iteratedDeriv_eq_positive_line {q : ℕ} (χ : DirichletCharacter ℂ q)
    (j : ℕ) (hj : 1 ≤ j) (k : ℕ) (t : ℝ) {y c : ℝ} (hy : 0 < y) (hc : 0 < c) :
    (y : ℂ) ^ k * iteratedDeriv k (GL2AFEWeight.weight χ j t) y =
      (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * verticalIntegral (scaledIntegrand χ j k t y) c := by
  rw [iteratedDeriv_eq_lineDerivative χ j hj k t hc hy, lineDerivative]
  rw [verticalIntegral]
  simp_rw [← normalized_integrand_eq χ j k t hy]
  rw [integral_const_mul]
  simp only [AFEWeight.line]
  ring

theorem multiplier_at_zero (k : ℕ) (hk : 1 ≤ k) : multiplier k 0 = 0 := by
  unfold multiplier
  apply Finset.prod_eq_zero (Finset.mem_range.mpr (show 0 < k by omega))
  simp

theorem scaledNumerator_zero {q : ℕ} (χ : DirichletCharacter ℂ q)
    (j k : ℕ) (hk : 1 ≤ k) (t y : ℝ) : scaledNumerator χ j k t y 0 = 0 := by
  simp only [scaledNumerator, multiplier_at_zero k hk, zero_mul]

theorem differentiableAt_scaledNumerator {q : ℕ} (χ : DirichletCharacter ℂ q)
    (j k : ℕ) (t : ℝ) {y : ℝ} (hy : 0 < y) {z : ℂ} (hz : -(1 / 2 : ℝ) < z.re) :
    DifferentiableAt ℂ (scaledNumerator χ j k t y) z :=
  ((differentiable_multiplier k).differentiableAt).mul
    (GL2AFEWeightResidue.differentiableAt_numerator χ j t hy hz)

theorem lineConstant_le (k : ℕ) {c δ : ℝ} (hc : |c| ≤ |δ|) :
    lineConstant k c ≤ lineConstant k δ := by
  unfold lineConstant
  exact Finset.prod_le_prod₀ (fun r _ => by positivity) (fun r _ => by linarith)

theorem exists_scaledNumerator_strip_majorant {q : ℕ} (χ : DirichletCharacter ℂ q)
    (j k : ℕ) (t : ℝ) {y δ : ℝ} (hy : 0 < y) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) :
    ∃ A : ℝ, 0 < A ∧ ∀ c ∈ Icc (-δ) δ, ∀ v : ℝ,
      ‖scaledNumerator χ j k t y (AFEWeight.line c v)‖ ≤ A * GL2AFEWeight.envelope j k v := by
  obtain ⟨A, hA, hb⟩ := GL2AFEWeightResidue.exists_numerator_strip_majorant χ j t hy hδ hδ'
  have hK := lineConstant_pos k δ
  refine ⟨lineConstant k δ * A, by positivity, ?_⟩
  intro c hc v
  have hkc : lineConstant k c ≤ lineConstant k δ :=
    lineConstant_le k (by rw [abs_of_pos hδ]; exact abs_le.mpr hc)
  have hm : ‖multiplier k (AFEWeight.line c v)‖ ≤ lineConstant k δ * (1 + |v|) ^ k :=
    (norm_multiplier_line_le k c v).trans (mul_le_mul_of_nonneg_right hkc (by positivity))
  rw [scaledNumerator, norm_mul]
  calc
    _ ≤ (lineConstant k δ * (1 + |v|) ^ k) * (A * GL2AFEWeight.envelope j 0 v) :=
      mul_le_mul hm (hb c hc v) (norm_nonneg _) (by positivity)
    _ = _ := by simp only [GL2AFEWeight.envelope, pow_zero, one_mul]; ring

theorem integrable_scaled_positive_line {q : ℕ} (χ : DirichletCharacter ℂ q)
    (j : ℕ) (hj : 1 ≤ j) (k : ℕ) (t : ℝ) {y c : ℝ} (hy : 0 < y) (hc : 0 < c) :
    Integrable (fun v : ℝ => scaledIntegrand χ j k t y (AFEWeight.line c v)) := by
  simpa only [normalized_integrand_eq χ j k t hy] using
    (integrable_line χ j hj k t hy hc).const_mul ((y : ℂ) ^ k)

theorem continuous_scaled_negative_line {q : ℕ} (χ : DirichletCharacter ℂ q)
    (j k : ℕ) (t : ℝ) {y δ : ℝ} (hy : 0 < y) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) :
    Continuous (fun v : ℝ => scaledIntegrand χ j k t y (AFEWeight.line (-δ) v)) := by
  exact ((differentiable_multiplier k).continuous.comp (by unfold AFEWeight.line; fun_prop)).mul
    (GL2AFEWeightResidue.continuous_negative_line χ j t hy hδ hδ')

theorem integrable_scaled_negative_line {q : ℕ} (χ : DirichletCharacter ℂ q)
    (j : ℕ) (hj : 1 ≤ j) (k : ℕ) (t : ℝ) {y δ : ℝ} (hy : 0 < y) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) :
    Integrable (fun v : ℝ => scaledIntegrand χ j k t y (AFEWeight.line (-δ) v)) := by
  obtain ⟨A, hA, hb⟩ := exists_scaledNumerator_strip_majorant χ j k t hy hδ hδ'
  apply ((GL2AFEWeight.integrable_envelope j k hj).const_mul (A / δ)).mono'
    (continuous_scaled_negative_line χ j k t hy hδ hδ').aestronglyMeasurable
  apply Eventually.of_forall
  intro v
  have hn : δ ≤ ‖AFEWeight.line (-δ) v‖ := by
    simpa [AFEWeight.line, abs_of_pos hδ] using Complex.abs_re_le_norm (AFEWeight.line (-δ) v)
  rw [scaledIntegrand_eq, norm_div]
  calc
    _ ≤ (A * GL2AFEWeight.envelope j k v) / δ :=
      div_le_div₀ (mul_nonneg hA.le (GL2AFEWeight.envelope_nonneg j k v))
        (hb (-δ) ⟨le_rfl, by linarith⟩ v) hδ hn
    _ = _ := by ring

theorem horizontal_scaledIntegrand_tendsto {q : ℕ} (χ : DirichletCharacter ℂ q)
    (j k : ℕ) (t : ℝ) {y δ : ℝ} (hy : 0 < y) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4)
    {l : Filter ℝ} (habs : Tendsto (fun v : ℝ => |v|) l atTop)
    (henv : Tendsto (GL2AFEWeight.envelope j k) l (𝓝 0)) :
    Tendsto (horizontalIntegral (scaledIntegrand χ j k t y) (-δ) δ) l (𝓝 0) := by
  obtain ⟨A, hA, hb⟩ := exists_scaledNumerator_strip_majorant χ j k t hy hδ hδ'
  apply squeeze_zero_norm'
  · filter_upwards [habs.eventually (eventually_ge_atTop (1 : ℝ))] with v hv
    apply norm_horizontalIntegral_le _ (-δ) δ v (fun v => A * GL2AFEWeight.envelope j k v)
    intro c hc
    rw [uIcc_of_le (by linarith : -δ ≤ δ)] at hc
    have hn : 1 ≤ ‖AFEWeight.line c v‖ := hv.trans (by
      simpa [AFEWeight.line] using Complex.abs_im_le_norm (AFEWeight.line c v))
    change ‖scaledIntegrand χ j k t y (AFEWeight.line c v)‖ ≤ _
    rw [scaledIntegrand_eq, norm_div]
    exact (div_le_self (norm_nonneg _) hn).trans (hb c hc v)
  · simpa using (henv.const_mul A).mul_const |δ - -δ|

/-- Every positive-order derivative has zero residue at z=0. -/
theorem normalized_iteratedDeriv_eq_negative_line {q : ℕ} (χ : DirichletCharacter ℂ q)
    (j : ℕ) (hj : 1 ≤ j) (k : ℕ) (hk : 1 ≤ k) (t : ℝ)
    {y δ : ℝ} (hy : 0 < y) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) :
    (y : ℂ) ^ k * iteratedDeriv k (GL2AFEWeight.weight χ j t) y =
      (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * verticalIntegral (scaledIntegrand χ j k t y) (-δ) := by
  have hF : DifferentiableOn ℂ (scaledNumerator χ j k t y) {z | z.re ∈ uIcc (-δ) δ} := by
    intro z hz
    rw [mem_ofPred_eq, uIcc_of_le (by linarith : -δ ≤ δ)] at hz
    exact (differentiableAt_scaledNumerator χ j k t hy (by linarith [hz.1])).differentiableWithinAt
  have hp := integrable_scaled_positive_line χ j hj k t hy hδ
  have hn := integrable_scaled_negative_line χ j hj k t hy hδ hδ'
  have he := GL2AFEWeight.envelope_tendsto j k hj
  have hr := GL2AFEWeightResidue.vertical_residue_formula_on (scaledNumerator χ j k t y) δ hδ hF
    (by simpa only [scaledIntegrand_eq, AFEWeight.line] using hp)
    (by simpa only [scaledIntegrand_eq, AFEWeight.line, ofReal_neg] using hn)
    (by simpa only [scaledIntegrand_eq] using
      (horizontal_scaledIntegrand_tendsto χ j k t hy hδ hδ' tendsto_abs_atTop_atTop
        (he.mono_left atTop_le_cocompact)))
    (by simpa only [scaledIntegrand_eq] using
      (horizontal_scaledIntegrand_tendsto χ j k t hy hδ hδ' tendsto_abs_atBot_atTop
        (he.mono_left atBot_le_cocompact)))
  rw [scaledNumerator_zero χ j k hk, mul_zero, sub_eq_zero] at hr
  rw [normalized_iteratedDeriv_eq_positive_line χ j hj k t hy hδ]
  congr 1
  simpa only [scaledIntegrand_eq] using hr

theorem exists_scaled_negative_line_bound (j k : ℕ) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (t y : ℝ), 0 < y → ∀ v : ℝ,
      ‖scaledIntegrand χ j k t y (AFEWeight.line (-δ) v)‖ ≤
        C * (1 + |t|) ^ (-(j : ℝ) * δ) * y ^ δ * GL2AFEWeight.envelope j k v := by
  obtain ⟨C, hC, hb⟩ := GL2AFEWeightResidue.exists_negative_line_bound j δ hδ hδ'
  have hK := lineConstant_pos k (-δ)
  refine ⟨lineConstant k (-δ) * C, by positivity, ?_⟩
  intro q χ t y hy v
  rw [scaledIntegrand, norm_mul]
  calc
    _ ≤ (lineConstant k (-δ) * (1 + |v|) ^ k) *
        (C * (1 + |t|) ^ (-(j : ℝ) * δ) * y ^ δ * GL2AFEWeight.envelope j 0 v) :=
      mul_le_mul (norm_multiplier_line_le k (-δ) v) (hb q χ t y hy v) (norm_nonneg _) (by positivity)
    _ = _ := by simp only [GL2AFEWeight.envelope, pow_zero, one_mul]; ring

/-- Every positive-order normalized derivative has the sharp subscale bound. -/
theorem exists_iteratedDeriv_subscale (j : ℕ) (hj : 1 ≤ j) (k : ℕ) (hk : 1 ≤ k)
    (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (t y : ℝ), 0 < y →
      y ^ k * ‖iteratedDeriv k (GL2AFEWeight.weight χ j t) y‖ ≤
        C * (1 + |t|) ^ (-(j : ℝ) * δ) * y ^ δ := by
  obtain ⟨C, hC, hb⟩ := exists_scaled_negative_line_bound j k δ hδ hδ'
  refine ⟨(2 * Real.pi)⁻¹ * C * (|∫ v : ℝ, GL2AFEWeight.envelope j k v| + 1), by positivity, ?_⟩
  intro q χ t y hy
  have hi : ‖verticalIntegral (scaledIntegrand χ j k t y) (-δ)‖ ≤
      (C * (1 + |t|) ^ (-(j : ℝ) * δ) * y ^ δ) * (∫ v : ℝ, GL2AFEWeight.envelope j k v) := by
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le ((GL2AFEWeight.integrable_envelope j k hj).const_mul _)
      (Eventually.of_forall (hb q χ t y hy))
  have hid := congrArg norm (normalized_iteratedDeriv_eq_negative_line χ j hj k hk t hy hδ hδ')
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy,
    abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹)] at hid
  rw [hid]
  calc
    _ ≤ (2 * Real.pi)⁻¹ * ((C * (1 + |t|) ^ (-(j : ℝ) * δ) * y ^ δ) *
        (∫ v : ℝ, GL2AFEWeight.envelope j k v)) := mul_le_mul_of_nonneg_left hi (by positivity)
    _ ≤ (2 * Real.pi)⁻¹ * ((C * (1 + |t|) ^ (-(j : ℝ) * δ) * y ^ δ) *
        (|∫ v : ℝ, GL2AFEWeight.envelope j k v| + 1)) := by
      gcongr
      exact (le_abs_self _).trans (by linarith)
    _ = _ := by ring

/-- Full rapid decay for every actual normalized ordinary y derivative. -/
theorem exists_iteratedDeriv_full_decay (j : ℕ) (hj : 1 ≤ j) (k : ℕ) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (t y : ℝ), 0 < y →
      y ^ k * ‖iteratedDeriv k (GL2AFEWeight.weight χ j t) y‖ ≤
        C * (1 + y / (1 + |t|) ^ j) ^ (-A) := by
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
  · simpa only [pow_zero, one_mul, iteratedDeriv_zero] using
      GL2AFEWeightResidue.exists_weight_full_decay j hj A hA
  obtain ⟨C, hC, hsmall⟩ := exists_iteratedDeriv_subscale j hj k hk (1 / 4) (by norm_num) le_rfl
  obtain ⟨n, hn⟩ := exists_nat_gt A
  let m : ℕ := n + 1
  have hm : 1 ≤ m := by omega
  have hAm : A ≤ 2 * (m : ℝ) := by dsimp [m]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨D, hD, hlarge⟩ := exists_iteratedDeriv_decay j hj k m hm
  refine ⟨max (1 + C) D * 2 ^ A, by positivity, ?_⟩
  intro q χ t y hy
  have hH : 0 < 1 + |t| := by positivity
  have hs : y ^ k * ‖iteratedDeriv k (GL2AFEWeight.weight χ j t) y‖ ≤
      1 + C * (y / (1 + |t|) ^ j) ^ (1 / 4 : ℝ) := by
    rw [GL2AFEWeightResidue.scaled_rpow hH hy]
    nlinarith [hsmall q χ t y hy]
  have hl : y ^ k * ‖iteratedDeriv k (GL2AFEWeight.weight χ j t) y‖ ≤
      D * (y / (1 + |t|) ^ j) ^ (-(2 * (m : ℝ))) := by
    rw [GL2AFEWeightResidue.scaled_rpow hH hy]
    have he : -(j : ℝ) * -(2 * (m : ℝ)) = ((2 * j * m : ℕ) : ℝ) := by push_cast; ring
    rw [he, Real.rpow_natCast]
    simpa only [mul_assoc] using hlarge q χ t y hy
  exact GL2AFEWeightResidue.full_decay_of_two_bounds (by positivity) hC.le hD.le (by norm_num) hA.le hAm hs hl

end DirichletWeylBound.GL2AFEWeightFullDerivative
