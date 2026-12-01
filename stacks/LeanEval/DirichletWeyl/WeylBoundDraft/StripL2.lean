module

public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.StripL2

open Complex MeasureTheory Filter Set
open scoped Topology

local notation "conj" => starRingEnd ℂ

def wideStrip : Set ℂ := {z | -(1 / 2 : ℝ) < z.re ∧ z.re < 3 / 2}
def middleStrip : Set ℂ := {z | -(1 / 4 : ℝ) ≤ z.re ∧ z.re ≤ 5 / 4}
def innerStrip : Set ℂ := {z | -(1 / 8 : ℝ) < z.re ∧ z.re < 9 / 8}

theorem isOpen_wideStrip : IsOpen wideStrip := by
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

theorem isOpen_innerStrip : IsOpen innerStrip := by
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

theorem middleStrip_subset_wideStrip : middleStrip ⊆ wideStrip := by
  intro z hz
  constructor <;> dsimp [middleStrip, wideStrip] at * <;> linarith [hz.1, hz.2]

theorem continuous_vertical {f : ℂ → ℂ} (hf : ContinuousOn f wideStrip)
    {z : ℂ} (hz : z ∈ wideStrip) : Continuous (fun y : ℝ => f (z + I * y)) := by
  apply hf.comp_continuous (by fun_prop)
  intro y
  simpa [wideStrip] using hz

theorem norm_le_uniform_bound {f : ℂ → ℂ} {A b : ℝ} (hA : 0 ≤ A) (hb : 0 < b)
    (hbound : ∀ z ∈ middleStrip, ‖f z‖ ≤ A * Real.exp (-b * z.im ^ 2))
    {z : ℂ} (hz : z ∈ middleStrip) : ‖f z‖ ≤ A := by
  apply (hbound z hz).trans
  apply mul_le_of_le_one_right hA
  apply Real.exp_le_one_iff.mpr
  nlinarith [sq_nonneg z.im]

theorem integrable_vertical_norm {f : ℂ → ℂ} {A b x : ℝ}
    (hf : DifferentiableOn ℂ f wideStrip) (_hA : 0 ≤ A) (hb : 0 < b)
    (hbound : ∀ z ∈ middleStrip, ‖f z‖ ≤ A * Real.exp (-b * z.im ^ 2))
    (hx : (x : ℂ) ∈ middleStrip) :
    Integrable (fun y : ℝ => ‖f ((x : ℂ) + I * y)‖) := by
  have hc := continuous_vertical hf.continuousOn (middleStrip_subset_wideStrip hx)
  apply ((integrable_exp_neg_mul_sq hb).const_mul A).mono' hc.norm.aestronglyMeasurable
  apply Eventually.of_forall
  intro y
  simpa using hbound ((x : ℂ) + I * y) (by simpa [middleStrip] using hx)

theorem integrable_vertical_norm_sq {f : ℂ → ℂ} {A b x : ℝ}
    (hf : DifferentiableOn ℂ f wideStrip) (_hA : 0 ≤ A) (hb : 0 < b)
    (hbound : ∀ z ∈ middleStrip, ‖f z‖ ≤ A * Real.exp (-b * z.im ^ 2))
    (hx : (x : ℂ) ∈ middleStrip) :
    Integrable (fun y : ℝ => ‖f ((x : ℂ) + I * y)‖ ^ 2) := by
  have hc := continuous_vertical hf.continuousOn (middleStrip_subset_wideStrip hx)
  apply ((integrable_exp_neg_mul_sq (by positivity : 0 < 2 * b)).const_mul (A ^ 2)).mono'
    (hc.norm.pow 2).aestronglyMeasurable
  apply Eventually.of_forall
  intro y
  have h := hbound ((x : ℂ) + I * y) (by simpa [middleStrip] using hx)
  simp only [add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re, zero_mul, one_mul, zero_add] at h
  have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
  have he : (Real.exp (-b * y ^ 2)) ^ 2 = Real.exp (-(2 * b) * y ^ 2) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  change |‖f ((x : ℂ) + I * y)‖ ^ 2| ≤ A ^ 2 * Real.exp (-(2 * b) * y ^ 2)
  rw [abs_of_nonneg (sq_nonneg _)]
  simpa only [mul_pow, he] using hs

theorem norm_deriv_le_eight_mul {f : ℂ → ℂ} {A b : ℝ}
    (hf : DifferentiableOn ℂ f wideStrip) (hA : 0 ≤ A) (hb : 0 < b)
    (hbound : ∀ z ∈ middleStrip, ‖f z‖ ≤ A * Real.exp (-b * z.im ^ 2))
    {z : ℂ} (hz : -(1 / 8 : ℝ) ≤ z.re ∧ z.re ≤ 9 / 8) :
    ‖deriv f z‖ ≤ 8 * A := by
  have hball : Metric.closedBall z (1 / 8) ⊆ middleStrip := by
    intro w hw
    have hdist : ‖w - z‖ ≤ (1 / 8 : ℝ) := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hw
    have hr : |w.re - z.re| ≤ (1 / 8 : ℝ) := by
      exact (Complex.abs_re_le_norm (w - z)).trans hdist
    have hr' := abs_le.mp hr
    constructor <;> linarith [hz.1, hz.2, hr'.1, hr'.2]
  have hwide := hball.trans middleStrip_subset_wideStrip
  have hd : DiffContOnCl ℂ f (Metric.ball z (1 / 8)) :=
    DiffContOnCl.mk_ball (hf.mono (Metric.ball_subset_closedBall.trans hwide))
      (hf.continuousOn.mono hwide)
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 8)
    hd (fun w hw => norm_le_uniform_bound hA hb hbound (hball (Metric.sphere_subset_closedBall hw)))
  convert h using 1; ring

noncomputable def pairing (f : ℂ → ℂ) (x : ℝ) (z : ℂ) : ℂ :=
  ∫ y : ℝ, f (z + I * y) * conj (f ((x : ℂ) + I * y))

noncomputable def lineMass (f : ℂ → ℂ) (x : ℝ) : ℝ :=
  ∫ y : ℝ, ‖f ((x : ℂ) + I * y)‖ ^ 2

theorem integrable_pairing {f : ℂ → ℂ} {A b x : ℝ}
    (hf : DifferentiableOn ℂ f wideStrip) (hA : 0 ≤ A) (hb : 0 < b)
    (hbound : ∀ z ∈ middleStrip, ‖f z‖ ≤ A * Real.exp (-b * z.im ^ 2))
    (hx : (x : ℂ) ∈ middleStrip) {z : ℂ} (hz : z ∈ middleStrip) :
    Integrable (fun y : ℝ => f (z + I * y) * conj (f ((x : ℂ) + I * y))) := by
  have hxcont := continuous_vertical hf.continuousOn (middleStrip_subset_wideStrip hx)
  have hzcont := continuous_vertical hf.continuousOn (middleStrip_subset_wideStrip hz)
  apply ((integrable_vertical_norm hf hA hb hbound hx).const_mul A).mono'
    (hzcont.mul (continuous_star.comp hxcont)).aestronglyMeasurable
  apply Eventually.of_forall
  intro y
  change ‖f (z + I * y) * conj (f ((x : ℂ) + I * y))‖ ≤ A * ‖f ((x : ℂ) + I * y)‖
  simp only [norm_mul, norm_conj]
  exact mul_le_mul_of_nonneg_right
    (norm_le_uniform_bound hA hb hbound (by simpa [middleStrip] using hz)) (norm_nonneg _)

theorem differentiableOn_pairing {f : ℂ → ℂ} {A b x : ℝ}
    (hf : DifferentiableOn ℂ f wideStrip) (hA : 0 ≤ A) (hb : 0 < b)
    (hbound : ∀ z ∈ middleStrip, ‖f z‖ ≤ A * Real.exp (-b * z.im ^ 2))
    (hx : (x : ℂ) ∈ middleStrip) : DifferentiableOn ℂ (pairing f x) innerStrip := by
  have hi : innerStrip ⊆ middleStrip := by
    intro z hz
    constructor <;> dsimp [innerStrip, middleStrip] at * <;> linarith [hz.1, hz.2]
  have hgnorm := integrable_vertical_norm hf hA hb hbound hx
  have hgcont := continuous_vertical hf.continuousOn (middleStrip_subset_wideStrip hx)
  intro z hz
  have hnhds : innerStrip ∈ 𝓝 z := isOpen_innerStrip.mem_nhds hz
  have hmeas : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable
      (fun y : ℝ => f (w + I * y) * conj (f ((x : ℂ) + I * y))) volume := by
    filter_upwards [hnhds] with w hw
    exact ((continuous_vertical hf.continuousOn (middleStrip_subset_wideStrip (hi hw))).mul
      (continuous_star.comp hgcont)).aestronglyMeasurable
  have hdmeas : AEStronglyMeasurable
      (fun y : ℝ => deriv f (z + I * y) * conj (f ((x : ℂ) + I * y))) volume :=
    ((continuous_vertical (hf.deriv isOpen_wideStrip).continuousOn
      (middleStrip_subset_wideStrip (hi hz))).mul (continuous_star.comp hgcont)).aestronglyMeasurable
  have hdom : ∀ᵐ y : ℝ, ∀ w ∈ innerStrip,
      ‖deriv f (w + I * y) * conj (f ((x : ℂ) + I * y))‖ ≤
        (8 * A) * ‖f ((x : ℂ) + I * y)‖ := by
    apply Eventually.of_forall
    intro y w hw
    simp only [norm_mul, norm_conj]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply norm_deriv_le_eight_mul hf hA hb hbound
    have hw' : -(1 / 8 : ℝ) < w.re ∧ w.re < 9 / 8 := hw
    simpa using And.intro hw'.1.le hw'.2.le
  have hderiv : ∀ᵐ y : ℝ, ∀ w ∈ innerStrip,
      HasDerivAt (fun z : ℂ => f (z + I * y) * conj (f ((x : ℂ) + I * y)))
        (deriv f (w + I * y) * conj (f ((x : ℂ) + I * y))) w := by
    apply Eventually.of_forall
    intro y w hw
    have hmem : w + I * y ∈ wideStrip := by
      simpa [wideStrip] using middleStrip_subset_wideStrip (hi hw)
    have hd := hf.hasDerivAt (isOpen_wideStrip.mem_nhds hmem)
    simpa using (hd.comp w ((hasDerivAt_id w).add_const (I * (y : ℂ)))).mul_const
      (conj (f ((x : ℂ) + I * y)))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hnhds hmeas
    (integrable_pairing hf hA hb hbound hx (hi hz)) hdmeas hdom
    (hgnorm.const_mul (8 * A)) hderiv).2.differentiableAt.differentiableWithinAt

theorem vertical_translate_eq (z : ℂ) (y : ℝ) :
    z + I * y = (z.re : ℂ) + I * ((y + z.im : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [add_comm]

theorem integrable_shifted_norm_sq {f : ℂ → ℂ} {A b : ℝ}
    (hf : DifferentiableOn ℂ f wideStrip) (hA : 0 ≤ A) (hb : 0 < b)
    (hbound : ∀ z ∈ middleStrip, ‖f z‖ ≤ A * Real.exp (-b * z.im ^ 2))
    {z : ℂ} (hz : z ∈ middleStrip) : Integrable (fun y : ℝ => ‖f (z + I * y)‖ ^ 2) := by
  have h := (integrable_vertical_norm_sq hf hA hb hbound
    (show (z.re : ℂ) ∈ middleStrip by simpa [middleStrip] using hz)).comp_add_right z.im
  convert h using 1
  funext y
  rw [vertical_translate_eq z y]

theorem integral_shifted_norm_sq (f : ℂ → ℂ) (z : ℂ) :
    (∫ y : ℝ, ‖f (z + I * y)‖ ^ 2) = lineMass f z.re := by
  simp_rw [vertical_translate_eq z]
  exact integral_add_right_eq_self (μ := volume) (fun y : ℝ => ‖f ((z.re : ℂ) + I * y)‖ ^ 2) z.im

theorem lineMass_nonneg (f : ℂ → ℂ) (x : ℝ) : 0 ≤ lineMass f x :=
  integral_nonneg fun _ => sq_nonneg _

theorem pairing_self (f : ℂ → ℂ) (x : ℝ) : pairing f x x = (lineMass f x : ℂ) := by
  unfold pairing lineMass
  simp_rw [Complex.mul_conj', ← Complex.ofReal_pow]
  exact integral_complex_ofReal

theorem norm_pairing_self (f : ℂ → ℂ) (x : ℝ) : ‖pairing f x x‖ = lineMass f x := by
  rw [pairing_self, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (lineMass_nonneg f x)]

theorem norm_pairing_le_uniform {f : ℂ → ℂ} {A b x : ℝ}
    (hf : DifferentiableOn ℂ f wideStrip) (hA : 0 ≤ A) (hb : 0 < b)
    (hbound : ∀ z ∈ middleStrip, ‖f z‖ ≤ A * Real.exp (-b * z.im ^ 2))
    (hx : (x : ℂ) ∈ middleStrip) {z : ℂ} (hz : z ∈ middleStrip) :
    ‖pairing f x z‖ ≤ A * ∫ y : ℝ, ‖f ((x : ℂ) + I * y)‖ := by
  calc
    ‖pairing f x z‖ ≤ ∫ y : ℝ, ‖f (z + I * y) * conj (f ((x : ℂ) + I * y))‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ y : ℝ, A * ‖f ((x : ℂ) + I * y)‖ := by
      apply integral_mono (integrable_pairing hf hA hb hbound hx hz).norm
        ((integrable_vertical_norm hf hA hb hbound hx).const_mul A)
      intro y
      simp only [norm_mul, norm_conj]
      exact mul_le_mul_of_nonneg_right
        (norm_le_uniform_bound hA hb hbound (by simpa [middleStrip] using hz)) (norm_nonneg _)
    _ = A * ∫ y : ℝ, ‖f ((x : ℂ) + I * y)‖ := integral_const_mul _ _

theorem norm_pairing_le_average {f : ℂ → ℂ} {A b x : ℝ}
    (hf : DifferentiableOn ℂ f wideStrip) (hA : 0 ≤ A) (hb : 0 < b)
    (hbound : ∀ z ∈ middleStrip, ‖f z‖ ≤ A * Real.exp (-b * z.im ^ 2))
    (hx : (x : ℂ) ∈ middleStrip) {z : ℂ} (hz : z ∈ middleStrip) :
    ‖pairing f x z‖ ≤ (lineMass f z.re + lineMass f x) / 2 := by
  have hsz := integrable_shifted_norm_sq hf hA hb hbound hz
  have hsx := integrable_vertical_norm_sq hf hA hb hbound hx
  calc
    ‖pairing f x z‖ ≤ ∫ y : ℝ, ‖f (z + I * y) * conj (f ((x : ℂ) + I * y))‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ y : ℝ, (‖f (z + I * y)‖ ^ 2 + ‖f ((x : ℂ) + I * y)‖ ^ 2) / 2 := by
      apply integral_mono (integrable_pairing hf hA hb hbound hx hz).norm
        ((hsz.add hsx).div_const 2)
      intro y
      simp only [norm_mul, norm_conj]
      change ‖f (z + I * y)‖ * ‖f ((x : ℂ) + I * y)‖ ≤
        (‖f (z + I * y)‖ ^ 2 + ‖f ((x : ℂ) + I * y)‖ ^ 2) / 2
      nlinarith [sq_nonneg (‖f (z + I * y)‖ - ‖f ((x : ℂ) + I * y)‖)]
    _ = (lineMass f z.re + lineMass f x) / 2 := by
      rw [integral_div, integral_add hsz hsx, integral_shifted_norm_sq]
      rfl

/-- Integral three-lines bound obtained by applying scalar three-lines to a fixed-target pairing. -/
theorem lineMass_le_boundary_sum {f : ℂ → ℂ} {A b x : ℝ}
    (hf : DifferentiableOn ℂ f wideStrip) (hA : 0 ≤ A) (hb : 0 < b)
    (hbound : ∀ z ∈ middleStrip, ‖f z‖ ≤ A * Real.exp (-b * z.im ^ 2))
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : lineMass f x ≤ lineMass f 0 + lineMass f 1 := by
  let C := (lineMass f 0 + lineMass f 1 + lineMass f x) / 2
  have hC : 0 ≤ C := by
    dsimp [C]
    have h0 := lineMass_nonneg f 0
    have h1 := lineMass_nonneg f 1
    have hx := lineMass_nonneg f x
    positivity
  have hx : (x : ℂ) ∈ middleStrip := by
    constructor <;> simp only [ofReal_re] <;> linarith
  have hunit : HadamardThreeLines.verticalClosedStrip 0 1 ⊆ innerStrip := by
    intro z hz
    have hz' : 0 ≤ z.re ∧ z.re ≤ 1 := hz
    constructor <;> linarith [hz'.1, hz'.2]
  have hi : innerStrip ⊆ middleStrip := by
    intro z hz
    constructor <;> linarith [hz.1, hz.2]
  have hopen : HadamardThreeLines.verticalStrip 0 1 ⊆
      HadamardThreeLines.verticalClosedStrip 0 1 := by
    intro z hz
    exact ⟨hz.1.le, hz.2.le⟩
  have hclosure : closure (HadamardThreeLines.verticalStrip 0 1) ⊆
      HadamardThreeLines.verticalClosedStrip 0 1 :=
    closure_minimal hopen (isClosed_Icc.preimage Complex.continuous_re)
  have hdiff := differentiableOn_pairing hf hA hb hbound hx
  have hdc : DiffContOnCl ℂ (pairing f x) (HadamardThreeLines.verticalStrip 0 1) :=
    ⟨hdiff.mono (hopen.trans hunit), hdiff.continuousOn.mono (hclosure.trans hunit)⟩
  have hbounded : BddAbove ((norm ∘ pairing f x) '' HadamardThreeLines.verticalClosedStrip 0 1) := by
    refine ⟨A * ∫ y : ℝ, ‖f ((x : ℂ) + I * y)‖, ?_⟩
    rintro r ⟨z, hz, rfl⟩
    exact norm_pairing_le_uniform hf hA hb hbound hx (hi (hunit hz))
  have hleft : ∀ z ∈ Complex.re ⁻¹' ({0} : Set ℝ), ‖pairing f x z‖ ≤ C := by
    intro z hz
    have hz0 : z.re = 0 := hz
    have hzmid : z ∈ middleStrip := by constructor <;> rw [hz0] <;> norm_num
    have h := norm_pairing_le_average hf hA hb hbound hx hzmid
    rw [hz0] at h
    dsimp [C]
    linarith [lineMass_nonneg f 1]
  have hright : ∀ z ∈ Complex.re ⁻¹' ({1} : Set ℝ), ‖pairing f x z‖ ≤ C := by
    intro z hz
    have hz1 : z.re = 1 := hz
    have hzmid : z ∈ middleStrip := by constructor <;> rw [hz1] <;> norm_num
    have h := norm_pairing_le_average hf hA hb hbound hx hzmid
    rw [hz1] at h
    dsimp [C]
    linarith [lineMass_nonneg f 0]
  have h := HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' (pairing f x)
    (z := (x : ℂ)) (by exact ⟨hx0, hx1⟩) hdc hbounded hleft hright
  have hp : C ^ (1 - x) * C ^ x = C := by
    rw [← Real.rpow_add' hC (by linarith : 1 - x + x ≠ 0)]
    rw [show 1 - x + x = 1 by ring, Real.rpow_one]
  rw [norm_pairing_self, ofReal_re, hp] at h
  dsimp [C] at h
  linarith

/-- A holomorphic function with uniform Gaussian decay in a neighborhood of the unit strip
has integrable squared norms on all vertical lines, bounded by the sum of the two boundary masses. -/
theorem gaussian_strip_l2 (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f {z | -(1 / 2 : ℝ) < z.re ∧ z.re < 3 / 2})
    (hdecay : ∃ A : ℝ, 0 ≤ A ∧ ∃ b : ℝ, 0 < b ∧
      ∀ z : ℂ, -(1 / 4 : ℝ) ≤ z.re ∧ z.re ≤ 5 / 4 →
        ‖f z‖ ≤ A * Real.exp (-b * z.im ^ 2)) :
    Integrable (fun y : ℝ => ‖f (I * y)‖ ^ 2) ∧
    Integrable (fun y : ℝ => ‖f (1 + I * y)‖ ^ 2) ∧
    ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      Integrable (fun y : ℝ => ‖f ((x : ℂ) + I * y)‖ ^ 2) ∧
      (∫ y : ℝ, ‖f ((x : ℂ) + I * y)‖ ^ 2) ≤
        (∫ y : ℝ, ‖f (I * y)‖ ^ 2) + ∫ y : ℝ, ‖f (1 + I * y)‖ ^ 2 := by
  obtain ⟨A, hA, b, hb, hbound⟩ := hdecay
  have hx0 : ((0 : ℝ) : ℂ) ∈ middleStrip := by constructor <;> norm_num
  have hx1 : ((1 : ℝ) : ℂ) ∈ middleStrip := by constructor <;> norm_num
  refine ⟨?_, ?_, ?_⟩
  · simpa using integrable_vertical_norm_sq hf hA hb hbound hx0
  · simpa using integrable_vertical_norm_sq hf hA hb hbound hx1
  · intro x hx0 hx1
    have hx : (x : ℂ) ∈ middleStrip := by constructor <;> simp only [ofReal_re] <;> linarith
    refine ⟨integrable_vertical_norm_sq hf hA hb hbound hx, ?_⟩
    simpa [lineMass] using lineMass_le_boundary_sum hf hA hb hbound hx0 hx1

end DirichletWeylBound.StripL2
