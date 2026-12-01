module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GL2WideGamma

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.GL2WideWeight
open Complex Set GL2InteriorWeight

/-- A fixed closed strip strictly inside the original holomorphy strip, across the reciprocal zero. -/
def closedStrip : Set ℂ := {z | |z.im| ≤ 3/4}

theorem closedStrip_subset : closedStrip ⊆ GL2ComplexWeight.strip := by
  intro z hz
  change |z.im| < 1
  change |z.im| ≤ 3/4 at hz
  linarith

theorem neg_mem {z : ℂ} (hz : z ∈ closedStrip) : -z ∈ closedStrip := by
  simpa only [closedStrip,Set.mem_ofPred_eq,neg_im,abs_neg] using hz

theorem point_re_bounds {z : ℂ} (hz : z ∈ closedStrip) :
    -(1/4 : ℝ) ≤ (GL2ComplexWeight.point z).re ∧ (GL2ComplexWeight.point z).re ≤ 5/4 := by
  have h := abs_le.mp (show |z.im| ≤ 3/4 from hz)
  simp only [GL2ComplexWeight.point, add_re, div_ofNat_re, one_re, mul_re, I_re, I_im,
    zero_mul, one_mul, zero_sub]
  constructor <;> linarith

/-- Actual Mellin-Re2 Gamma pair bound with no division by a possibly zero Gamma factor. -/
theorem pair_bound {q : ℕ} (χ : DirichletCharacter ℂ q) {z : ℂ} (hz : z ∈ closedStrip)
    (j : ℕ) (v : ℝ) :
    ‖GL2ComplexWeight.pairRatio χ z (AFEWeight.line 2 v)‖^j ≤
      3^(2*j) * (1+|z.re|)^(2*j) * Real.exp ((12*(j:ℝ))*|v|) := by
  have hb (w : ℂ) (hw : w ∈ closedStrip) :
      ‖χ.gammaFactor (GL2ComplexWeight.point w+AFEWeight.line 2 v) *
        GL2ComplexWeight.reciprocalGammaFactor χ (GL2ComplexWeight.point w)‖ ≤
        3*(1+|w.re|)*Real.exp (6*|v|) := by
    have h := GL2WideGamma.gammaFactor_ratio_le χ (point_re_bounds hw).1 (point_re_bounds hw).2 w.re v
    rw [← point_line w 2 v, ← point_eq_re w] at h
    exact h
  have hp : ‖GL2ComplexWeight.pairRatio χ z (AFEWeight.line 2 v)‖ ≤
      (3*(1+|z.re|)*Real.exp (6*|v|))^2 := by
    rw [GL2ComplexWeight.pairRatio, norm_mul, pow_two]
    exact mul_le_mul (hb z hz) (by simpa only [neg_re,abs_neg] using hb (-z) (neg_mem hz))
      (norm_nonneg _) (by positivity)
  calc
    _ ≤ ((3*(1+|z.re|)*Real.exp (6*|v|))^2)^j := pow_le_pow_left₀ (norm_nonneg _) hp j
    _ = _ := by
      rw [← pow_mul, mul_pow, mul_pow, ← Real.exp_nat_mul]
      congr 1
      congr 1
      push_cast
      ring

/-- Uniform wide-strip estimates for the original Mellin-Re2 GL2 weights and all normalized y jets. -/
theorem exists_scaledJet_bound (j : ℕ) (hj : 1 ≤ j) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (z : ℂ), z ∈ closedStrip →
      ∀ y : ℝ, 0 < y → ‖GL2ComplexWeight.scaledJet χ j k z y‖ ≤
        C*(1+|z.re|)^(2*j)*y^(-2:ℝ) := by
  refine ⟨lineBound j k 0 2 (3^(2*j)) (12*(j:ℝ)),
    lineBound_pos _ _ _ (by norm_num) (by positivity) _, ?_⟩
  intro q χ z hz y hy
  have h := norm_scaled_line_le_of_pair χ j hj k 0 z hy (by norm_num : (2:ℝ) ≠ 0)
    (by positivity : (0:ℝ) ≤ 3^(2*j))
    (μ := (2*j:ℕ)) (K := 12*(j:ℝ)) (fun v => by
      simpa only [pow_zero,mul_one,Real.rpow_natCast] using pair_bound χ hz j v)
  simpa only [GL2ComplexWeight.scaledJet,VerticalContour.verticalIntegral,AFEWeight.line,
    Real.rpow_natCast] using h

end DirichletWeylBound.GL2WideWeight
