module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GL2ExtendedWeightBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.ComplexIntegralHolomorphyOn

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.GL2ExtendedHolomorphy
open Complex MeasureTheory Set Filter GL2ComplexWeight
open scoped Topology

def strip : Set ℂ := {z | |z.im|<3/2}
lemma isOpen_strip : IsOpen strip := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

lemma re_point_line {z : ℂ} (hz : z ∈ strip) (v : ℝ) :
    (1 : ℝ) ≤ (point z + AFEWeight.line 2 v).re ∧ (point z + AFEWeight.line 2 v).re ≤ 4 := by
  have h := abs_lt.mp (show |z.im| < 3/2 from hz)
  simp only [point, AFEWeight.line, add_re, div_ofNat_re, one_re, mul_re, I_re, I_im,
    zero_mul, one_mul, zero_sub, ofReal_re, ofReal_im, mul_zero, sub_zero]
  constructor <;> linarith

lemma neg_mem_strip {z : ℂ} (hz : z ∈ strip) : -z ∈ strip := by
  change |(-z).im| < 3/2
  simpa only [neg_im, abs_neg] using (show |z.im| < 3/2 from hz)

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

lemma line_bound {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ)
    {z : ℂ} (hz : z∈strip) {x : ℝ} (hx : 0<x) (v : ℝ) :
    ‖GL2ComplexWeight.scaledIntegrand χ j 0 z x (AFEWeight.line 2 v)‖≤
      (x^(-2:ℝ)*3^(2*j)*Real.exp (8*(j:ℝ))/2)*(1+|z.re|)^(2*j)*GL2AFEWeight.envelope j 0 v := by
  have hpair := GL2ExtendedWeightBound.pair_bound (χ:=χ) (z:=z) (show z∈GL2ExtendedWeightBound.closedStrip from (show |z.im|<3/2 from hz).le) j v
  simp only [GL2ComplexWeight.scaledIntegrand,GL2AFEWeightDerivative.multiplier_zero,one_mul]
  rw [GL2ComplexWeight.norm_integrand χ j z hx]
  calc
    _ ≤ (x^(-2:ℝ)*(3^(2*j)*(1+|z.re|)^(2*j)*Real.exp ((12*(j:ℝ))*|v|))*
        Real.exp (2*(j:ℝ)*(2^2-v^2)))/2 := by
      apply div_le_div₀ (by positivity) (by gcongr) (by norm_num)
      exact AFEWeight.realPart_le_norm_line 2 v
    _ = _ := by
      simp only [GL2AFEWeight.envelope,pow_zero,one_mul]
      rw [show 2*(j:ℝ)*(2^2-v^2)=8*(j:ℝ)+(-(2*(j:ℝ))*v^2) by ring,Real.exp_add,
        show 12*(j:ℝ)*|v|-2*(j:ℝ)*v^2=12*(j:ℝ)*|v|+(-(2*(j:ℝ))*v^2) by ring,Real.exp_add]
      ring

/-- The actual Re2 Mellin definition is holomorphic on a wider strip than its initial API. -/
theorem analytic_weight {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1≤j)
    {x : ℝ} (hx : 0<x) : AnalyticOnNhd ℂ (fun z => GL2ComplexWeight.weight χ j z x) strip := by
  have hI : AnalyticOnNhd ℂ (fun z => ∫v : ℝ,GL2ComplexWeight.scaledIntegrand χ j 0 z x (AFEWeight.line 2 v)) strip := by
    apply ComplexIntegralHolomorphyOn.analyticOnNhd_integral _ isOpen_strip
      (fun z hz => (continuous_line_scaledIntegrand χ j 0 hz hx).aestronglyMeasurable)
    · exact Eventually.of_forall fun v z hz => (differentiableAt_scaledIntegrand χ j 0 hz x v).differentiableWithinAt
    · intro K hK hsub
      obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn
        (by fun_prop : Continuous (fun z : ℂ => 1+|z.re|)).continuousOn
      let C : ℝ := x^(-2:ℝ)*3^(2*j)*Real.exp (8*(j:ℝ))/2
      refine ⟨fun v : ℝ => (C*(|M|+1)^(2*j))*GL2AFEWeight.envelope j 0 v,
        (GL2AFEWeight.integrable_envelope j 0 hj).const_mul _,?_⟩
      apply Eventually.of_forall
      intro v z hz
      apply (line_bound χ j (hsub hz) hx v).trans
      have hzM : 1+|z.re|≤|M|+1 := by
        have hb := hM z hz
        rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)] at hb
        linarith [le_abs_self M]
      dsimp [C]
      gcongr
      exact GL2AFEWeight.envelope_nonneg j 0 v
  intro z hz
  exact analyticAt_const.mul (hI z hz)

end DirichletWeylBound.GL2ExtendedHolomorphy
