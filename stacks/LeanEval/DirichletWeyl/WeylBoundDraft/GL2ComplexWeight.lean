module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GL2AFEWeightFullDerivative
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.GL2ComplexWeight

open Complex MeasureTheory Set Filter Metric GL2AFEWeightDerivative
open scoped Topology ContDiff

noncomputable def point (z : ℂ) : ℂ := 1/2 + I*z

def strip : Set ℂ := {z | |z.im| < 1}

lemma isOpen_strip : IsOpen strip := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

noncomputable def reciprocalGammaFactor {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  (χ.gammaFactor s)⁻¹

lemma differentiable_reciprocalGammaFactor {q : ℕ} (χ : DirichletCharacter ℂ q) :
    Differentiable ℂ (reciprocalGammaFactor χ) := by
  classical
  unfold reciprocalGammaFactor DirichletCharacter.gammaFactor
  split_ifs
  · exact Complex.differentiable_Gammaℝ_inv
  · exact Complex.differentiable_Gammaℝ_inv.comp (differentiable_id.add_const 1)

noncomputable def inversePair {q : ℕ} (χ : DirichletCharacter ℂ q) (z : ℂ) : ℂ :=
  reciprocalGammaFactor χ (point z) * reciprocalGammaFactor χ (point (-z))

lemma differentiable_inversePair {q : ℕ} (χ : DirichletCharacter ℂ q) : Differentiable ℂ (inversePair χ) :=
  ((differentiable_reciprocalGammaFactor χ).comp (by unfold point; fun_prop)).mul
    ((differentiable_reciprocalGammaFactor χ).comp (by unfold point; fun_prop))

noncomputable def pairRatio {q : ℕ} (χ : DirichletCharacter ℂ q) (z s : ℂ) : ℂ :=
  (χ.gammaFactor (point z + s) * reciprocalGammaFactor χ (point z)) *
    (χ.gammaFactor (point (-z) + s) * reciprocalGammaFactor χ (point (-z)))

noncomputable def integrand {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (z : ℂ) (y : ℝ) (s : ℂ) : ℂ :=
  (y : ℂ)^(-s) * (pairRatio χ z s)^j * exp (((2*j : ℕ) : ℂ)*s^2) / s

noncomputable def scaledIntegrand {q : ℕ} (χ : DirichletCharacter ℂ q) (j k : ℕ)
    (z : ℂ) (y : ℝ) (s : ℂ) : ℂ := multiplier k s * integrand χ j z y s

noncomputable def scaledJet {q : ℕ} (χ : DirichletCharacter ℂ q) (j k : ℕ) (z : ℂ) (y : ℝ) : ℂ :=
  (((2*Real.pi)⁻¹ : ℝ) : ℂ) * ∫ v : ℝ, scaledIntegrand χ j k z y (AFEWeight.line 2 v)

noncomputable def weight {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (z : ℂ) (y : ℝ) : ℂ :=
  scaledJet χ j 0 z y

lemma pairRatio_real {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (s : ℂ) :
    pairRatio χ (t : ℂ) s = GL2AFEWeight.pairRatio χ t s := by
  simp only [pairRatio, point, reciprocalGammaFactor, GL2AFEWeight.pairRatio, AFEWeight.criticalPoint,
    Complex.ofReal_neg, div_eq_mul_inv]

lemma integrand_real {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (t y : ℝ) (s : ℂ) :
    integrand χ j (t : ℂ) y s = GL2AFEWeight.integrand χ j t y s := by
  rw [integrand, pairRatio_real, GL2AFEWeight.integrand]

lemma weight_real {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (t y : ℝ) :
    weight χ j (t : ℂ) y = GL2AFEWeight.weight χ j t y := by
  simp only [weight, scaledJet, scaledIntegrand, multiplier_zero, one_mul, integrand_real,
    GL2AFEWeight.weight, VerticalContour.verticalIntegral, AFEWeight.line]

lemma scaledJet_real {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1 ≤ j)
    (k : ℕ) (t : ℝ) {y : ℝ} (hy : 0 < y) :
    scaledJet χ j k (t : ℂ) y = (y : ℂ)^k * iteratedDeriv k (GL2AFEWeight.weight χ j t) y := by
  rw [GL2AFEWeightFullDerivative.normalized_iteratedDeriv_eq_positive_line χ j hj k t hy (by norm_num : (0 : ℝ) < 2)]
  simp only [scaledJet, scaledIntegrand, integrand_real, GL2AFEWeightFullDerivative.scaledIntegrand,
    VerticalContour.verticalIntegral, AFEWeight.line]

lemma pairRatio_neg {q : ℕ} (χ : DirichletCharacter ℂ q) (z s : ℂ) : pairRatio χ (-z) s = pairRatio χ z s := by
  simp only [pairRatio, neg_neg]
  ring

lemma scaledJet_neg {q : ℕ} (χ : DirichletCharacter ℂ q) (j k : ℕ) (z : ℂ) (y : ℝ) :
    scaledJet χ j k (-z) y = scaledJet χ j k z y := by
  simp only [scaledJet, scaledIntegrand, integrand, pairRatio_neg]

lemma weight_neg {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (z : ℂ) (y : ℝ) :
    weight χ j (-z) y = weight χ j z y := scaledJet_neg χ j 0 z y

lemma re_point_line {z : ℂ} (hz : z ∈ strip) (v : ℝ) :
    (1/2 : ℝ) ≤ (point z + AFEWeight.line 2 v).re ∧ (point z + AFEWeight.line 2 v).re ≤ 4 := by
  have h := abs_lt.mp (show |z.im| < 1 from hz)
  simp only [point, AFEWeight.line, add_re, div_ofNat_re, one_re, mul_re, I_re, I_im,
    zero_mul, one_mul, zero_sub, ofReal_re, ofReal_im, mul_zero, sub_zero]
  constructor <;> linarith

lemma neg_mem_strip {z : ℂ} (hz : z ∈ strip) : -z ∈ strip := by
  change |(-z).im| < 1
  simpa only [neg_im, abs_neg] using (show |z.im| < 1 from hz)

lemma differentiableAt_pairRatio {q : ℕ} (χ : DirichletCharacter ℂ q) {z : ℂ} (hz : z ∈ strip) (v : ℝ) :
    DifferentiableAt ℂ (fun z => pairRatio χ z (AFEWeight.line 2 v)) z := by
  have hp := (re_point_line hz v).1
  have hn := (re_point_line (neg_mem_strip hz) v).1
  have hgp : DifferentiableAt ℂ (fun w => χ.gammaFactor (point w + AFEWeight.line 2 v)) z := by
    apply DifferentiableAt.comp z (g := χ.gammaFactor) (f := fun w : ℂ => point w + AFEWeight.line 2 v)
    · exact AFEWeight.differentiableAt_gammaFactor χ (by linarith)
    · unfold point; fun_prop
  have hgn : DifferentiableAt ℂ (fun w => χ.gammaFactor (point (-w) + AFEWeight.line 2 v)) z := by
    apply DifferentiableAt.comp z (g := χ.gammaFactor) (f := fun w : ℂ => point (-w) + AFEWeight.line 2 v)
    · exact AFEWeight.differentiableAt_gammaFactor χ (by linarith)
    · unfold point; fun_prop
  exact (hgp.mul ((differentiable_reciprocalGammaFactor χ).differentiableAt.comp z (by unfold point; fun_prop))).mul
    (hgn.mul ((differentiable_reciprocalGammaFactor χ).differentiableAt.comp z (by unfold point; fun_prop)))

lemma differentiableAt_scaledIntegrand {q : ℕ} (χ : DirichletCharacter ℂ q) (j k : ℕ)
    {z : ℂ} (hz : z ∈ strip) (y v : ℝ) :
    DifferentiableAt ℂ (fun z => scaledIntegrand χ j k z y (AFEWeight.line 2 v)) z := by
  exact ((((differentiableAt_pairRatio χ hz v).pow j).const_mul _).mul_const _ |>.div_const _).const_mul _

lemma continuous_line_scaledIntegrand {q : ℕ} (χ : DirichletCharacter ℂ q) (j k : ℕ)
    {z : ℂ} (hz : z ∈ strip) {y : ℝ} (hy : 0 < y) :
    Continuous (fun v : ℝ => scaledIntegrand χ j k z y (AFEWeight.line 2 v)) := by
  have hg (w : ℂ) (hw : w ∈ strip) : Continuous (fun v : ℝ => χ.gammaFactor (point w + AFEWeight.line 2 v)) := by
    apply ContinuousOn.comp_continuous (s := {s : ℂ | 0 < s.re})
      (fun s hs => (AFEWeight.differentiableAt_gammaFactor χ hs).continuousAt.continuousWithinAt)
      (by unfold AFEWeight.line; fun_prop)
    intro v
    have := (re_point_line hw v).1
    change 0 < (point w + AFEWeight.line 2 v).re
    linarith
  have hp : Continuous (fun v : ℝ => (y : ℂ)^(-AFEWeight.line 2 v)) :=
    (by unfold AFEWeight.line; fun_prop : Continuous (fun v : ℝ => -AFEWeight.line 2 v)).const_cpow
      (Or.inl (by exact_mod_cast hy.ne'))
  have hr : Continuous (fun v : ℝ => pairRatio χ z (AFEWeight.line 2 v)) :=
    ((hg z hz).mul continuous_const).mul ((hg (-z) (neg_mem_strip hz)).mul continuous_const)
  have hs : ∀ v : ℝ, AFEWeight.line 2 v ≠ 0 := by
    intro v he
    have := congrArg Complex.re he
    norm_num [AFEWeight.line] at this
  exact ((GL2AFEWeightDerivative.differentiable_multiplier k).continuous.comp (by unfold AFEWeight.line; fun_prop)).mul
    (((hp.mul (hr.pow j)).mul (by unfold AFEWeight.line; fun_prop)).div (by unfold AFEWeight.line; fun_prop) hs)

lemma norm_integrand {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (z : ℂ)
    {y : ℝ} (hy : 0 < y) (c v : ℝ) :
    ‖integrand χ j z y (AFEWeight.line c v)‖ = y ^ (-c) * ‖pairRatio χ z (AFEWeight.line c v)‖ ^ j *
      Real.exp (2 * (j : ℝ) * (c ^ 2 - v ^ 2)) / ‖AFEWeight.line c v‖ := by
  rw [integrand, norm_div, norm_mul, norm_mul, norm_pow,
    Complex.norm_cpow_eq_rpow_re_of_pos hy, Complex.norm_exp]
  congr 2
  · simp [AFEWeight.line]
  · congr 1
    simp [AFEWeight.line, pow_two]

lemma pairRatio_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (z s : ℂ) :
    pairRatio χ z s = (χ.gammaFactor (point z + s) * χ.gammaFactor (point (-z) + s)) * inversePair χ z := by
  unfold pairRatio inversePair
  ring

/-- Local compact domination keeps the genuine reciprocal Gamma factors, including their zeros. -/
lemma compact_domination {q : ℕ} (χ : DirichletCharacter ℂ q) (j k : ℕ)
    {S : Set ℂ} (hS : IsCompact S) (hsub : S ⊆ strip) :
    ∃ A : ℝ, 0 < A ∧ ∀ z ∈ S, ∀ y : ℝ, 0 < y → ∀ v : ℝ,
      ‖scaledIntegrand χ j k z y (AFEWeight.line 2 v)‖ ≤
        A * y ^ (-2 : ℝ) * GL2AFEWeight.envelope j k v := by
  obtain ⟨K, hK, hgamma⟩ := CompletedKernelGrowth.exists_gammaFactor_bound 4 (by norm_num)
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn (differentiable_inversePair χ).continuous.continuousOn
  let D := K^2 * (|B| + 1)
  have hD : 0 < D := by dsimp [D]; positivity
  have hL := lineConstant_pos k (2 : ℝ)
  refine ⟨lineConstant k 2 * D^j * Real.exp (8*j) / 2, by positivity, ?_⟩
  intro z hz y hy v
  have hpair : ‖pairRatio χ z (AFEWeight.line 2 v)‖ ≤ D := by
    rw [pairRatio_eq, norm_mul, norm_mul]
    have hp := re_point_line (hsub hz) v
    have hn := re_point_line (neg_mem_strip (hsub hz)) v
    calc
      _ ≤ (K*K) * (|B|+1) := mul_le_mul
        (mul_le_mul (hgamma χ _ hp.1 hp.2) (hgamma χ _ hn.1 hn.2) (norm_nonneg _) hK.le)
        ((hB z hz).trans (by linarith [le_abs_self B])) (norm_nonneg _) (by positivity)
      _ = D := by dsimp [D]; ring
  have hbase : ‖integrand χ j z y (AFEWeight.line 2 v)‖ ≤
      y ^ (-2 : ℝ) * D^j * Real.exp (8*j) * Real.exp (-2*(j : ℝ)*v^2) / 2 := by
    rw [norm_integrand χ j z hy]
    calc
      _ ≤ (y ^ (-2 : ℝ) * D^j * Real.exp (2*(j : ℝ)*(2^2-v^2))) / ‖AFEWeight.line 2 v‖ := by gcongr
      _ ≤ (y ^ (-2 : ℝ) * D^j * Real.exp (2*(j : ℝ)*(2^2-v^2))) / 2 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) (AFEWeight.realPart_le_norm_line 2 v)
      _ = _ := by rw [show 2*(j : ℝ)*(2^2-v^2) = 8*j + (-2*(j : ℝ)*v^2) by ring, Real.exp_add]; ring
  have he : Real.exp (-2*(j : ℝ)*v^2) ≤ Real.exp (12*(j : ℝ)*|v|-2*(j : ℝ)*v^2) := by
    apply Real.exp_le_exp.mpr
    have : 0 ≤ 12*(j : ℝ)*|v| := by positivity
    linarith
  rw [scaledIntegrand, norm_mul]
  calc
    _ ≤ (lineConstant k 2 * (1+|v|)^k) *
        (y ^ (-2 : ℝ) * D^j * Real.exp (8*j) * Real.exp (-2*(j : ℝ)*v^2) / 2) :=
      mul_le_mul (norm_multiplier_line_le k 2 v) hbase (norm_nonneg _) (by positivity)
    _ ≤ (lineConstant k 2 * (1+|v|)^k) *
        (y ^ (-2 : ℝ) * D^j * Real.exp (8*j) * Real.exp (12*(j : ℝ)*|v|-2*(j : ℝ)*v^2) / 2) := by gcongr
    _ = _ := by unfold GL2AFEWeight.envelope; ring

lemma integrable_scaledIntegrand {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1 ≤ j)
    (k : ℕ) {z : ℂ} (hz : z ∈ strip) {y : ℝ} (hy : 0 < y) :
    Integrable (fun v : ℝ => scaledIntegrand χ j k z y (AFEWeight.line 2 v)) := by
  obtain ⟨A, hA, hb⟩ := compact_domination χ j k isCompact_singleton (singleton_subset_iff.mpr hz)
  apply ((GL2AFEWeight.integrable_envelope j k hj).const_mul (A*y^(-2 : ℝ))).mono'
    (continuous_line_scaledIntegrand χ j k hz hy).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun v => hb z (mem_singleton z) y hy v)

/-- Real-direction difference quotients give measurable complex spectral derivatives. -/
lemma stronglyMeasurable_spectral_deriv {q : ℕ} (χ : DirichletCharacter ℂ q) (j k : ℕ)
    {z : ℂ} (hz : z ∈ strip) {y : ℝ} (hy : 0 < y) :
    StronglyMeasurable (fun v : ℝ => deriv (fun w : ℂ => scaledIntegrand χ j k w y (AFEWeight.line 2 v)) z) := by
  let F := fun (w : ℂ) (v : ℝ) => scaledIntegrand χ j k w y (AFEWeight.line 2 v)
  apply stronglyMeasurable_of_tendsto (atTop : Filter ℕ)
    (f := fun n v => (n : ℝ) • (F (z + (n : ℝ)⁻¹ • (1 : ℂ)) v - F z v))
  · intro n
    have hn : z + (n : ℝ)⁻¹ • (1 : ℂ) ∈ strip := by
      change |(z + (n : ℝ)⁻¹ • (1 : ℂ)).im| < 1
      simpa using (show |z.im| < 1 from hz)
    exact ((continuous_line_scaledIntegrand χ j k hn hy).stronglyMeasurable.sub
      (continuous_line_scaledIntegrand χ j k hz hy).stronglyMeasurable).const_smul (n : ℝ)
  · rw [tendsto_pi_nhds]
    intro v
    have h := (((differentiableAt_scaledIntegrand χ j k hz y v).hasDerivAt.hasFDerivAt.restrictScalars ℝ).lim_real (1 : ℂ)).comp
      (show Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop from tendsto_natCast_atTop_atTop)
    simpa [F, Function.comp_def] using h

/-- Cauchy's estimate on an actual compact neighborhood supplies the derivative majorant. -/
lemma differentiableAt_scaledJet {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1 ≤ j)
    (k : ℕ) {z : ℂ} (hz : z ∈ strip) {y : ℝ} (hy : 0 < y) :
    DifferentiableAt ℂ (fun w => scaledJet χ j k w y) z := by
  obtain ⟨R, hR, hRS⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_strip.mem_nhds hz)
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hB : ∀ w ∈ ball z r, closedBall w r ⊆ closedBall z R := by
    intro w hw x hx
    change dist x z ≤ R
    have hw' : dist w z < r := hw
    have hx' : dist x w ≤ r := hx
    have := dist_triangle x w z
    dsimp [r] at *
    linarith
  have hU : ball z r ⊆ strip := by
    intro w hw
    exact hRS (hB w hw (mem_closedBall_self hr.le))
  obtain ⟨A, hA, hb⟩ := compact_domination χ j k (isCompact_closedBall z R) hRS
  let F := fun (w : ℂ) (v : ℝ) => scaledIntegrand χ j k w y (AFEWeight.line 2 v)
  have hn : ball z r ∈ 𝓝 z := ball_mem_nhds z hr
  have hm : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (F w) volume := by
    filter_upwards [hn] with w hw
    exact (continuous_line_scaledIntegrand χ j k (hU hw) hy).aestronglyMeasurable
  have hd : ∀ᵐ v : ℝ, ∀ w ∈ ball z r,
      HasDerivAt (fun w => F w v) (deriv (fun w => F w v) w) w := by
    exact Eventually.of_forall (fun v w hw => (differentiableAt_scaledIntegrand χ j k (hU hw) y v).hasDerivAt)
  have hdomb : ∀ᵐ v : ℝ, ∀ w ∈ ball z r,
      ‖deriv (fun w => F w v) w‖ ≤ (A*y^(-2 : ℝ)/r) * GL2AFEWeight.envelope j k v := by
    apply Eventually.of_forall
    intro v w hw
    rw [← Complex.cderiv_eq_deriv isOpen_strip
      (fun u hu => (differentiableAt_scaledIntegrand χ j k hu y v).differentiableWithinAt) hr
      ((hB w hw).trans hRS)]
    calc
      _ ≤ (A*y^(-2 : ℝ)*GL2AFEWeight.envelope j k v)/r :=
        Complex.norm_cderiv_le hr (fun u hu => hb u (hB w hw (sphere_subset_closedBall hu)) y hy v)
      _ = _ := by ring
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le hn hm
    (integrable_scaledIntegrand χ j hj k hz hy)
    (stronglyMeasurable_spectral_deriv χ j k hz hy).aestronglyMeasurable hdomb
    ((GL2AFEWeight.integrable_envelope j k hj).const_mul (A*y^(-2 : ℝ)/r)) hd
  exact (h.2.const_mul (((2*Real.pi)⁻¹ : ℝ) : ℂ)).differentiableAt

lemma differentiableOn_scaledJet {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1 ≤ j)
    (k : ℕ) {y : ℝ} (hy : 0 < y) : DifferentiableOn ℂ (fun z => scaledJet χ j k z y) strip :=
  fun _ hz => (differentiableAt_scaledJet χ j hj k hz hy).differentiableWithinAt

lemma differentiableOn_weight {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1 ≤ j)
    {y : ℝ} (hy : 0 < y) : DifferentiableOn ℂ (fun z => weight χ j z y) strip :=
  differentiableOn_scaledJet χ j hj 0 hy

noncomputable def yIntegrand {q : ℕ} (χ : DirichletCharacter ℂ q) (j k : ℕ)
    (z : ℂ) (y : ℝ) (s : ℂ) : ℂ :=
  multiplier k s * (y : ℂ)^(-s - (k : ℂ)) * integrand χ j z 1 s

noncomputable def yJet {q : ℕ} (χ : DirichletCharacter ℂ q) (j k : ℕ) (z : ℂ) (y : ℝ) : ℂ :=
  (((2*Real.pi)⁻¹ : ℝ) : ℂ) * ∫ v : ℝ, yIntegrand χ j k z y (AFEWeight.line 2 v)

lemma base_integrand_factor {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ)
    (z : ℂ) (y : ℝ) (s : ℂ) : integrand χ j z y s = (y : ℂ)^(-s)*integrand χ j z 1 s := by
  simp only [integrand, Complex.ofReal_one, Complex.one_cpow, one_mul]
  ring

lemma yIntegrand_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ)
    (z : ℂ) (y : ℝ) (s : ℂ) : yIntegrand χ j 0 z y s = integrand χ j z y s := by
  simp only [yIntegrand, multiplier_zero, Nat.cast_zero, sub_zero, one_mul]
  exact (base_integrand_factor χ j z y s).symm

lemma continuous_line_yIntegrand {q : ℕ} (χ : DirichletCharacter ℂ q) (j k : ℕ)
    {z : ℂ} (hz : z ∈ strip) {y : ℝ} (hy : 0 < y) :
    Continuous (fun v : ℝ => yIntegrand χ j k z y (AFEWeight.line 2 v)) := by
  have hm : Continuous (fun v : ℝ => multiplier k (AFEWeight.line 2 v)) :=
    (differentiable_multiplier k).continuous.comp (by unfold AFEWeight.line; fun_prop)
  have hp : Continuous (fun v : ℝ => (y : ℂ) ^ (-AFEWeight.line 2 v - (k : ℂ))) := by
    apply Continuous.const_cpow
    · unfold AFEWeight.line; fun_prop
    · exact Or.inl (by exact_mod_cast hy.ne')
  have hb : Continuous (fun v : ℝ => integrand χ j z 1 (AFEWeight.line 2 v)) := by
    simpa only [scaledIntegrand, multiplier_zero, one_mul] using
      continuous_line_scaledIntegrand χ j 0 hz (by norm_num : (0 : ℝ) < 1)
  exact (hm.mul hp).mul hb

lemma compact_y_domination {q : ℕ} (χ : DirichletCharacter ℂ q) (j k : ℕ)
    {S : Set ℂ} (hS : IsCompact S) (hsub : S ⊆ strip) :
    ∃ A : ℝ, 0 < A ∧ ∀ z ∈ S, ∀ y : ℝ, 0 < y → ∀ v : ℝ,
      ‖yIntegrand χ j k z y (AFEWeight.line 2 v)‖ ≤
        A * y ^ (-2 - (k : ℝ)) * GL2AFEWeight.envelope j k v := by
  obtain ⟨A, hA, hb⟩ := compact_domination χ j k hS hsub
  refine ⟨A, hA, ?_⟩
  intro z hz y hy v
  have hb' := hb z hz 1 (by norm_num) v
  simp only [Real.one_rpow, mul_one, scaledIntegrand, norm_mul] at hb'
  rw [yIntegrand, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy]
  have he : (-AFEWeight.line 2 v - (k : ℂ)).re = -2-(k : ℝ) := by simp [AFEWeight.line]
  rw [he]
  calc
    _ = y ^ (-2-(k : ℝ)) * (‖multiplier k (AFEWeight.line 2 v)‖ * ‖integrand χ j z 1 (AFEWeight.line 2 v)‖) := by ring
    _ ≤ y ^ (-2-(k : ℝ)) * (A * GL2AFEWeight.envelope j k v) := mul_le_mul_of_nonneg_left hb' (by positivity)
    _ = _ := by ring

lemma integrable_yIntegrand {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1 ≤ j)
    (k : ℕ) {z : ℂ} (hz : z ∈ strip) {y : ℝ} (hy : 0 < y) :
    Integrable (fun v : ℝ => yIntegrand χ j k z y (AFEWeight.line 2 v)) := by
  obtain ⟨A, hA, hb⟩ := compact_y_domination χ j k isCompact_singleton (singleton_subset_iff.mpr hz)
  exact ((GL2AFEWeight.integrable_envelope j k hj).const_mul (A*y^(-2-(k : ℝ)))).mono'
    (continuous_line_yIntegrand χ j k hz hy).aestronglyMeasurable
    (Eventually.of_forall (hb z (mem_singleton z) y hy))

lemma hasDerivAt_yIntegrand {q : ℕ} (χ : DirichletCharacter ℂ q) (j k : ℕ) (z : ℂ)
    {y : ℝ} (hy : 0 < y) (v : ℝ) :
    HasDerivAt (fun y : ℝ => yIntegrand χ j k z y (AFEWeight.line 2 v))
      (yIntegrand χ j (k+1) z y (AFEWeight.line 2 v)) y := by
  have he : -AFEWeight.line 2 v - (k : ℂ) ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp only [sub_re, neg_re, natCast_re, zero_re] at hr
    have := Nat.cast_nonneg (α := ℝ) k
    simp only [AFEWeight.line, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, zero_mul, sub_self, add_zero] at hr
    linarith
  have hp := hasDerivAt_ofReal_cpow_const hy.ne' he
  convert (hp.const_mul (multiplier k (AFEWeight.line 2 v))).mul_const (integrand χ j z 1 (AFEWeight.line 2 v)) using 1
  all_goals try rfl
  all_goals
    try simp only [yIntegrand, multiplier_succ, Nat.cast_add, Nat.cast_one]
    try rw [show -AFEWeight.line 2 v - (k : ℂ) - 1 = -AFEWeight.line 2 v - ((k : ℂ) + 1) by ring]
    ring

lemma hasDerivAt_yJet {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1 ≤ j)
    (k : ℕ) {z : ℂ} (hz : z ∈ strip) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (yJet χ j k z) (yJet χ j (k+1) z y) y := by
  obtain ⟨A, hA, hb⟩ := compact_y_domination χ j (k+1) isCompact_singleton (singleton_subset_iff.mpr hz)
  have hn : Ioi (y/2) ∈ 𝓝 y := Ioi_mem_nhds (by linarith)
  have hm : ∀ᶠ x in 𝓝 y, AEStronglyMeasurable
      (fun v : ℝ => yIntegrand χ j k z x (AFEWeight.line 2 v)) volume := by
    filter_upwards [hn] with x hx
    exact (continuous_line_yIntegrand χ j k hz (by change y/2 < x at hx; linarith)).aestronglyMeasurable
  have hdomb : ∀ᵐ v : ℝ, ∀ x ∈ Ioi (y/2),
      ‖yIntegrand χ j (k+1) z x (AFEWeight.line 2 v)‖ ≤
        (A*(y/2)^(-2-((k+1 : ℕ) : ℝ)))*GL2AFEWeight.envelope j (k+1) v := by
    apply Eventually.of_forall
    intro v x hx
    have hx0 : 0 < x := by change y/2 < x at hx; linarith
    have hr := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < y/2) (le_of_lt hx)
      (by have := Nat.cast_nonneg (α := ℝ) (k+1); linarith : -2-((k+1 : ℕ) : ℝ) ≤ 0)
    exact (hb z (mem_singleton z) x hx0 v).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hA.le) (GL2AFEWeight.envelope_nonneg j (k+1) v))
  have hd : ∀ᵐ v : ℝ, ∀ x ∈ Ioi (y/2),
      HasDerivAt (fun x : ℝ => yIntegrand χ j k z x (AFEWeight.line 2 v))
        (yIntegrand χ j (k+1) z x (AFEWeight.line 2 v)) x := by
    exact Eventually.of_forall (fun v x hx => hasDerivAt_yIntegrand χ j k z (by change y/2 < x at hx; linarith) v)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le hn hm
    (integrable_yIntegrand χ j hj k hz hy)
    (continuous_line_yIntegrand χ j (k+1) hz hy).aestronglyMeasurable hdomb
    ((GL2AFEWeight.integrable_envelope j (k+1) hj).const_mul _) hd
  exact h.2.const_mul (((2*Real.pi)⁻¹ : ℝ) : ℂ)

lemma yJet_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (z : ℂ) (y : ℝ) :
    yJet χ j 0 z y = weight χ j z y := by
  simp only [yJet, weight, scaledJet, scaledIntegrand, multiplier_zero, one_mul, yIntegrand_zero]

lemma iteratedDeriv_eq_yJet {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1 ≤ j)
    (k : ℕ) {z : ℂ} (hz : z ∈ strip) {y : ℝ} (hy : 0 < y) :
    iteratedDeriv k (weight χ j z) y = yJet χ j k z y := by
  induction k generalizing y with
  | zero => simpa only [iteratedDeriv_zero] using (yJet_zero χ j z y).symm
  | succ k ih =>
    have heq : iteratedDeriv k (weight χ j z) =ᶠ[𝓝 y] yJet χ j k z := by
      filter_upwards [Ioi_mem_nhds hy] with x hx
      exact ih hx
    rw [iteratedDeriv_succ, heq.deriv_eq]
    exact (hasDerivAt_yJet χ j hj k hz hy).deriv

lemma scaled_yIntegrand {q : ℕ} (χ : DirichletCharacter ℂ q) (j k : ℕ) (z : ℂ)
    {y : ℝ} (hy : 0 < y) (s : ℂ) :
    (y : ℂ)^k * yIntegrand χ j k z y s = scaledIntegrand χ j k z y s := by
  have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have he : (y : ℂ)^k * (y : ℂ)^(-s-(k : ℂ)) = (y : ℂ)^(-s) := by
    rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hy0]
    congr 1
    ring
  rw [yIntegrand, scaledIntegrand, base_integrand_factor χ j z y s]
  calc
    _ = multiplier k s * ((y : ℂ)^k * (y : ℂ)^(-s-(k : ℂ))) * integrand χ j z 1 s := by ring
    _ = _ := by rw [he]; ring

/-- The holomorphic Mellin jets are the actual normalized y derivatives. -/
lemma scaledJet_eq_iteratedDeriv {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1 ≤ j)
    (k : ℕ) {z : ℂ} (hz : z ∈ strip) {y : ℝ} (hy : 0 < y) :
    scaledJet χ j k z y = (y : ℂ)^k * iteratedDeriv k (weight χ j z) y := by
  rw [iteratedDeriv_eq_yJet χ j hj k hz hy, scaledJet, yJet]
  have he : (∫ v : ℝ, scaledIntegrand χ j k z y (AFEWeight.line 2 v)) =
      (y : ℂ)^k * ∫ v : ℝ, yIntegrand χ j k z y (AFEWeight.line 2 v) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall (fun v => (scaled_yIntegrand χ j k z hy _).symm)
  rw [he]
  ring

end DirichletWeylBound.GL2ComplexWeight
