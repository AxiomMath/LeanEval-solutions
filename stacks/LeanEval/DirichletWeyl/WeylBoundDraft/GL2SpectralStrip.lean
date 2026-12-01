module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GL2SpectralRawGamma

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

open Complex Set MeasureTheory Filter
open scoped Topology

namespace DirichletWeylBound.GL2LargeMellinTail

def spectralStrip : Set ℂ := {z | |z.im| < 1/8}

lemma isOpen_spectralStrip : IsOpen spectralStrip :=
  isOpen_lt (continuous_abs.comp continuous_im) continuous_const

lemma point_line_re_bounds {z : ℂ} (hz : |z.im| ≤ 1/8) {c : ℝ} (hc : -(1/4 : ℝ) ≤ c) (v : ℝ) :
    (1/8 : ℝ) ≤ (GL2ComplexWeight.point z+AFEWeight.line c v).re ∧
      (GL2ComplexWeight.point z+AFEWeight.line c v).re ≤ c+1 := by
  have h := abs_le.mp hz
  simp only [GL2ComplexWeight.point, AFEWeight.line, add_re, div_ofNat_re, one_re, mul_re,
    I_re, I_im, zero_mul, one_mul, zero_sub, ofReal_re, ofReal_im, mul_zero, sub_zero]
  constructor <;> linarith

lemma differentiableAt_complex_integrand {q : ℕ} (χ : DirichletCharacter ℂ q) (j k : ℕ)
    {z : ℂ} (hz : |z.im| ≤ 1/8) {c : ℝ} (hc : -(1/4 : ℝ) ≤ c) (y v : ℝ) :
    DifferentiableAt ℂ (fun z => GL2ComplexWeight.scaledIntegrand χ j k z y (AFEWeight.line c v)) z := by
  have hp := (point_line_re_bounds hz hc v).1
  have hn := (point_line_re_bounds (z := -z) (by simpa using hz) hc v).1
  have hg (sgn : ℂ → ℂ) (hd : DifferentiableAt ℂ sgn z)
      (hpos : 0 < (GL2ComplexWeight.point (sgn z)+AFEWeight.line c v).re) :
      DifferentiableAt ℂ (fun w => χ.gammaFactor (GL2ComplexWeight.point (sgn w)+AFEWeight.line c v)) z :=
    (AFEWeight.differentiableAt_gammaFactor χ hpos).comp (g := χ.gammaFactor) z
      (show DifferentiableAt ℂ (fun w => GL2ComplexWeight.point (sgn w)+AFEWeight.line c v) z by
        unfold GL2ComplexWeight.point
        fun_prop)
  have hpair : DifferentiableAt ℂ (fun w => GL2ComplexWeight.pairRatio χ w (AFEWeight.line c v)) z := by
    unfold GL2ComplexWeight.pairRatio
    exact ((hg id differentiableAt_id (by simpa using (show 0 < (GL2ComplexWeight.point z+AFEWeight.line c v).re by linarith))).mul
      ((GL2ComplexWeight.differentiable_reciprocalGammaFactor χ).differentiableAt.comp z (by unfold GL2ComplexWeight.point; fun_prop))).mul
      ((hg Neg.neg differentiableAt_id.neg (by linarith)).mul
      ((GL2ComplexWeight.differentiable_reciprocalGammaFactor χ).differentiableAt.comp z (by unfold GL2ComplexWeight.point; fun_prop)))
  exact ((((hpair.pow j).const_mul _).mul_const _ |>.div_const _).const_mul _)

lemma analyticAt_complex_integrand {q : ℕ} (χ : DirichletCharacter ℂ q) (j k : ℕ)
    {z : ℂ} (hz : z ∈ spectralStrip) {c : ℝ} (hc : -(1/4 : ℝ) ≤ c) (y v : ℝ) :
    AnalyticAt ℂ (fun z => GL2ComplexWeight.scaledIntegrand χ j k z y (AFEWeight.line c v)) z := by
  exact (show DifferentiableOn ℂ (fun z => GL2ComplexWeight.scaledIntegrand χ j k z y (AFEWeight.line c v)) spectralStrip from
    fun w hw => (differentiableAt_complex_integrand χ j k (le_of_lt hw) hc y v).differentiableWithinAt).analyticAt
      (isOpen_spectralStrip.mem_nhds hz)

lemma complex_integrand_real {q : ℕ} (χ : DirichletCharacter ℂ q) (j k : ℕ) (t y : ℝ) (s : ℂ) :
    GL2ComplexWeight.scaledIntegrand χ j k (t : ℂ) y s =
      GL2AFEWeightFullDerivative.scaledIntegrand χ j k t y s := by
  simp only [GL2ComplexWeight.scaledIntegrand, GL2ComplexWeight.integrand_real,
    GL2AFEWeightFullDerivative.scaledIntegrand]

lemma exists_raw_strip_majorant (j k : ℕ) {c : ℝ} (hc : -(1/4 : ℝ) ≤ c) (hc0 : c ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (z : ℂ), |z.im| ≤ 1/8 →
      ∀ y : ℝ, 0 < y → ∀ v : ℝ,
      ‖GL2ComplexWeight.scaledIntegrand χ j k z y (AFEWeight.line c v)‖ ≤
        C*y^(-c)*Real.exp (20*(j : ℝ)*|z.re|)*(1+|v|)^k*Real.exp (-2*(j : ℝ)*v^2) := by
  obtain ⟨K,hK,hgamma⟩ := GL2InteriorWeight.exists_gammaFactor_strip_bound (1/8) (c+1) (by norm_num)
  obtain ⟨A,hA,hinv⟩ := exists_inversePair_narrow
  let D := K^2*A
  have hD : 0 < D := by dsimp [D]; positivity
  have hL := GL2AFEWeightDerivative.lineConstant_pos k c
  refine ⟨GL2AFEWeightDerivative.lineConstant k c*D^j*Real.exp (2*(j : ℝ)*c^2)/|c|, by positivity, ?_⟩
  intro q χ z hz y hy v
  have hp := point_line_re_bounds hz hc v
  have hn := point_line_re_bounds (z := -z) (by simpa using hz) hc v
  have hpair : ‖GL2ComplexWeight.pairRatio χ z (AFEWeight.line c v)‖ ≤ D*Real.exp (20*|z.re|) := by
    rw [GL2ComplexWeight.pairRatio_eq,norm_mul,norm_mul]
    calc
      _ ≤ (K*K)*(A*Real.exp (20*|z.re|)) := mul_le_mul
        (mul_le_mul (hgamma χ _ hp.1 hp.2) (hgamma χ _ hn.1 hn.2) (norm_nonneg _) hK.le)
        (hinv χ z hz) (norm_nonneg _) (by positivity)
      _ = _ := by dsimp [D]; ring
  have hpow : ‖GL2ComplexWeight.pairRatio χ z (AFEWeight.line c v)‖^j ≤ D^j*Real.exp (20*(j : ℝ)*|z.re|) := by
    calc
      _ ≤ (D*Real.exp (20*|z.re|))^j := pow_le_pow_left₀ (norm_nonneg _) hpair j
      _ = _ := by
        rw [mul_pow, ← Real.exp_nat_mul]
        congr 2
        ring
  have hden : |c| ≤ ‖AFEWeight.line c v‖ := by simpa [AFEWeight.line] using abs_re_le_norm (AFEWeight.line c v)
  rw [GL2ComplexWeight.scaledIntegrand,norm_mul,GL2ComplexWeight.norm_integrand χ j z hy]
  calc
    _ ≤ (GL2AFEWeightDerivative.lineConstant k c*(1+|v|)^k) *
        (y^(-c)*(D^j*Real.exp (20*(j : ℝ)*|z.re|))*Real.exp (2*(j : ℝ)*(c^2-v^2))/|c|) := by
      apply mul_le_mul (GL2AFEWeightDerivative.norm_multiplier_line_le k c v) _ (by positivity) (by positivity)
      exact (div_le_div_of_nonneg_right (by gcongr) (norm_nonneg _)).trans
        (div_le_div_of_nonneg_left (by positivity) (abs_pos.mpr hc0) hden)
    _ = _ := by rw [show 2*(j : ℝ)*(c^2-v^2) = 2*(j : ℝ)*c^2+(-2*(j : ℝ)*v^2) by ring,Real.exp_add]; ring

end DirichletWeylBound.GL2LargeMellinTail
