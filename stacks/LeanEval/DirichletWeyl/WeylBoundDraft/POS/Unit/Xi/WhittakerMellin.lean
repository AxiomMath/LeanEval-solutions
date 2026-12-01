module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.BetaIoi
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.MellinUnique
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.Shim1Strip
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.Whittaker
public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselKMellin
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalPoincareBessel

set_option maxSynthPendingDepth 3

/-!
# Mellin transform of the Whittaker function (S4b)
-/

@[expose] public section

noncomputable section

namespace DirichletWeylBound.POS.Unit.Xi

open MeasureTheory Set Filter Topology Complex

/-- The double-integral kernel of the Mellin transform of `e^{-t/2} W_{κ,μ}(t)`. -/
def whKer (κ μ ϖ : ℂ) (p : ℝ × ℝ) : ℂ :=
  (p.1 : ℂ) ^ (ϖ + μ - 1 / 2) * Complex.exp (-((p.1 : ℂ) * (1 + (p.2 : ℂ)))) *
    ((p.2 : ℂ) ^ (μ - κ - 1 / 2) * (1 + (p.2 : ℂ)) ^ (μ + κ - 1 / 2))

lemma whKer_measurable (κ μ ϖ : ℂ) : Measurable (whKer κ μ ϖ) := by
  unfold whKer
  fun_prop

lemma norm_whKer (κ μ ϖ : ℂ) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    ‖whKer κ μ ϖ (t, s)‖ =
      t ^ (ϖ + μ - 1 / 2).re * Real.exp (-(t * (1 + s))) *
        (s ^ (μ - κ - 1 / 2).re * (1 + s) ^ (μ + κ - 1 / 2).re) := by
  unfold whKer
  simp only [norm_mul]
  rw [Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_cpow_eq_rpow_re_of_pos hs,
    show (1 + (s : ℂ)) = ((1 + s : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), Complex.norm_exp]
  congr 3
  simp

lemma integrableOn_rpow_exp_neg {p r : ℝ} (hp : 0 < p) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => t ^ (p - 1) * Real.exp (-(r * t))) (Ioi 0) := by
  have h := (integrableOn_Ioi_comp_mul_left_iff (fun x : ℝ => Real.exp (-x) * x ^ (p - 1)) 0 hr).2
    (by simpa using Real.GammaIntegral_convergent hp)
  have h2 := h.const_mul (r ^ (-(p - 1)))
  refine IntegrableOn.congr_fun h2 (fun t ht => ?_) measurableSet_Ioi
  have ht : 0 < t := ht
  rw [Real.mul_rpow hr.le ht.le, ← mul_assoc, mul_comm (r ^ (-(p - 1))), mul_assoc,
    ← mul_assoc (r ^ (-(p - 1)))]
  have : r ^ (-(p - 1)) * r ^ (p - 1) = 1 := by
    rw [← Real.rpow_add hr]; simp
  rw [this]; ring

/-- inner (`t`) integral of the norm. -/
lemma integral_norm_whKer (κ μ ϖ : ℂ) (hz : 0 < (ϖ + μ + 1 / 2).re) {s : ℝ} (hs : 0 < s) :
    ∫ t in Ioi (0 : ℝ), ‖whKer κ μ ϖ (t, s)‖ =
      Real.Gamma (ϖ + μ + 1 / 2).re * ((s ^ (μ - κ - 1 / 2).re * (1 + s) ^ (μ + κ - 1 / 2).re) *
        (1 + s) ^ (-(ϖ + μ + 1 / 2).re)) := by
  have hr : 0 < 1 + s := by linarith
  have e : ∀ t ∈ Ioi (0 : ℝ), ‖whKer κ μ ϖ (t, s)‖ =
      (s ^ (μ - κ - 1 / 2).re * (1 + s) ^ (μ + κ - 1 / 2).re) *
        (t ^ ((ϖ + μ + 1 / 2).re - 1) * Real.exp (-((1 + s) * t))) := by
    intro t ht
    rw [norm_whKer κ μ ϖ ht hs]
    have : (ϖ + μ - 1 / 2).re = (ϖ + μ + 1 / 2).re - 1 := by simp; ring
    rw [this, mul_comm t (1 + s)]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi hz hr]
  have h1 : (1 / (1 + s)) ^ (ϖ + μ + 1 / 2).re = (1 + s) ^ (-(ϖ + μ + 1 / 2).re) := by
    rw [Real.rpow_neg hr.le, one_div, Real.inv_rpow hr.le]
  rw [h1]; ring

lemma integrable_whKer_left (κ μ ϖ : ℂ) (hz : 0 < (ϖ + μ + 1 / 2).re) {s : ℝ} (hs : 0 < s) :
    Integrable (fun t : ℝ => whKer κ μ ϖ (t, s)) (volume.restrict (Ioi 0)) := by
  have hr : 0 < 1 + s := by linarith
  have hm : AEStronglyMeasurable (fun t : ℝ => whKer κ μ ϖ (t, s)) (volume.restrict (Ioi 0)) :=
    ((whKer_measurable κ μ ϖ).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  rw [← integrable_norm_iff hm]
  have h := (integrableOn_rpow_exp_neg hz hr).const_mul
    (s ^ (μ - κ - 1 / 2).re * (1 + s) ^ (μ + κ - 1 / 2).re)
  refine IntegrableOn.congr_fun h (fun t ht => ?_) measurableSet_Ioi
  have ht : 0 < t := ht
  rw [norm_whKer κ μ ϖ ht hs]
  have : (ϖ + μ - 1 / 2).re = (ϖ + μ + 1 / 2).re - 1 := by simp; ring
  rw [this, mul_comm t (1 + s)]; ring

/-- Absolute integrability of the double-integral kernel. -/
theorem integrable_whKer (κ μ ϖ : ℂ) (ha : 0 < (μ - κ + 1 / 2).re) (hz : 0 < (ϖ + μ + 1 / 2).re)
    (hb : 0 < (ϖ - μ + 1 / 2).re) :
    Integrable (whKer κ μ ϖ) ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  rw [integrable_prod_iff' (whKer_measurable κ μ ϖ).aestronglyMeasurable]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact integrable_whKer_left κ μ ϖ hz hs
  · have hB := (beta_Ioi (a := (((μ - κ + 1 / 2).re : ℝ) : ℂ)) (b := (((ϖ - μ + 1 / 2).re : ℝ) : ℂ))
      (by simpa using ha) (by simpa using hb)).1
    have h := hB.norm.const_mul (Real.Gamma (ϖ + μ + 1 / 2).re)
    refine IntegrableOn.congr_fun h (fun s hs => ?_) measurableSet_Ioi
    have hs : 0 < s := hs
    have hr : 0 < 1 + s := by linarith
    rw [integral_norm_whKer κ μ ϖ hz hs, norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos hs,
      show (1 + (s : ℂ)) = ((1 + s : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos hr]
    have e1 : (μ - κ - 1 / 2).re = (μ - κ + 1 / 2).re - 1 := by simp; ring
    have e2 : (μ + κ - 1 / 2).re + -(ϖ + μ + 1 / 2).re =
        -((μ - κ + 1 / 2).re + (ϖ - μ + 1 / 2).re) := by simp; ring
    have e3 : ((((μ - κ + 1 / 2).re : ℝ) : ℂ) - 1).re = (μ - κ + 1 / 2).re - 1 := by simp
    have e4 : (-((((μ - κ + 1 / 2).re : ℝ) : ℂ) + (((ϖ - μ + 1 / 2).re : ℝ) : ℂ))).re =
        -((μ - κ + 1 / 2).re + (ϖ - μ + 1 / 2).re) := by simp
    rw [e1, e3, e4, ← e2, Real.rpow_add hr]; ring

lemma whittaker_eq_ker (κ μ ϖ : ℂ) {t : ℝ} (ht : 0 < t) :
    (t : ℂ) ^ (ϖ - 1) * (Complex.exp (-(t : ℂ) / 2) * whittakerW κ μ t) =
      (1 / Complex.Gamma (μ - κ + 1 / 2)) * ∫ s in Ioi (0 : ℝ), whKer κ μ ϖ (t, s) := by
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hpow : (t : ℂ) ^ (ϖ - 1) * (t : ℂ) ^ (μ + 1 / 2) = (t : ℂ) ^ (ϖ + μ - 1 / 2) := by
    rw [← Complex.cpow_add _ _ htC]; congr 1; ring
  have hker : ∀ s : ℝ, whKer κ μ ϖ (t, s) = ((t : ℂ) ^ (ϖ + μ - 1 / 2) * Complex.exp (-(t : ℂ))) *
      (Complex.exp (-(t : ℂ) * s) * (s : ℂ) ^ (μ - κ - 1 / 2) * (1 + (s : ℂ)) ^ (μ + κ - 1 / 2)) := by
    intro s
    unfold whKer
    have : Complex.exp (-((t : ℂ) * (1 + (s : ℂ)))) = Complex.exp (-(t : ℂ)) * Complex.exp (-(t : ℂ) * s) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [this]; ring
  have hexp : Complex.exp (-(t : ℂ) / 2) * Complex.exp (-(t : ℂ) / 2) = Complex.exp (-(t : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  simp_rw [hker]
  rw [integral_const_mul]
  unfold whittakerW
  rw [← hpow, ← hexp]
  ring
/-- The `t`-integral of the kernel at fixed `s`. -/
lemma integral_whKer_t (κ μ ϖ : ℂ) (hz : 0 < (ϖ + μ + 1 / 2).re) {s : ℝ} (hs : 0 < s) :
    ∫ t in Ioi (0 : ℝ), whKer κ μ ϖ (t, s) =
      Complex.Gamma (ϖ + μ + 1 / 2) *
        ((s : ℂ) ^ (μ - κ - 1 / 2) * (1 + (s : ℂ)) ^ (-(μ - κ + 1 / 2 + (ϖ - μ + 1 / 2)))) := by
  have hr : 0 < 1 + s := by linarith
  have hrC : (1 + (s : ℂ)) = ((1 + s : ℝ) : ℂ) := by push_cast; rfl
  have e : ∀ t ∈ Ioi (0 : ℝ), whKer κ μ ϖ (t, s) =
      ((s : ℂ) ^ (μ - κ - 1 / 2) * (1 + (s : ℂ)) ^ (μ + κ - 1 / 2)) *
        ((t : ℂ) ^ ((ϖ + μ + 1 / 2) - 1) * Complex.exp (-((1 + s : ℝ) * t))) := by
    intro t ht
    unfold whKer
    have : ϖ + μ - 1 / 2 = (ϖ + μ + 1 / 2) - 1 := by ring
    rw [this, hrC]; push_cast
    rw [show -((t : ℂ) * (1 + (s : ℂ))) = -((1 + (s : ℂ)) * (t : ℂ)) by ring]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
    Complex.integral_cpow_mul_exp_neg_mul_Ioi hz hr]
  have h1 : (1 / ((1 + s : ℝ) : ℂ)) ^ (ϖ + μ + 1 / 2) = (1 + (s : ℂ)) ^ (-(ϖ + μ + 1 / 2)) := by
    rw [one_div, Complex.inv_cpow_eq_ite,
      if_neg (by rw [Complex.arg_ofReal_of_nonneg hr.le]; exact Real.pi_pos.ne), Complex.cpow_neg, ← hrC]
  rw [h1]
  have hne : (1 + (s : ℂ)) ≠ 0 := by rw [hrC]; exact_mod_cast hr.ne'
  have : (1 + (s : ℂ)) ^ (μ + κ - 1 / 2) * (1 + (s : ℂ)) ^ (-(ϖ + μ + 1 / 2)) =
      (1 + (s : ℂ)) ^ (-(μ - κ + 1 / 2 + (ϖ - μ + 1 / 2))) := by
    rw [← Complex.cpow_add _ _ hne]; congr 1; ring
  rw [← this]; ring

/-- **Mellin transform of the Whittaker function**:
`∫₀^∞ e^{-t/2} t^{ϖ-1} W_{κ,μ}(t) dt = Γ(ϖ+μ+½)Γ(ϖ-μ+½)/Γ(ϖ+1-κ)`. -/
theorem whittakerW_mellin (κ μ ϖ : ℂ) (ha : 0 < (μ - κ + 1 / 2).re) (hz : 0 < (ϖ + μ + 1 / 2).re)
    (hb : 0 < (ϖ - μ + 1 / 2).re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (ϖ - 1) * (Complex.exp (-(t : ℂ) / 2) * whittakerW κ μ t))
        (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (ϖ - 1) * (Complex.exp (-(t : ℂ) / 2) * whittakerW κ μ t) =
        Complex.Gamma (ϖ + μ + 1 / 2) * Complex.Gamma (ϖ - μ + 1 / 2) / Complex.Gamma (ϖ + 1 - κ) := by
  have hint := integrable_whKer κ μ ϖ ha hz hb
  have hGa : Complex.Gamma (μ - κ + 1 / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos ha
  have heq : ∀ t ∈ Ioi (0 : ℝ), (t : ℂ) ^ (ϖ - 1) * (Complex.exp (-(t : ℂ) / 2) * whittakerW κ μ t) =
      (1 / Complex.Gamma (μ - κ + 1 / 2)) * ∫ s in Ioi (0 : ℝ), whKer κ μ ϖ (t, s) :=
    fun t ht => whittaker_eq_ker κ μ ϖ ht
  refine ⟨?_, ?_⟩
  · exact IntegrableOn.congr_fun (hint.integral_prod_left.const_mul _) (fun t ht => (heq t ht).symm)
      measurableSet_Ioi
  · rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
      integral_integral_swap (f := fun t s => whKer κ μ ϖ (t, s)) hint]
    have hbeta := (beta_Ioi ha hb).2
    have hcongr : ∫ s in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), whKer κ μ ϖ (t, s) =
        ∫ s in Ioi (0 : ℝ), Complex.Gamma (ϖ + μ + 1 / 2) *
          ((s : ℂ) ^ ((μ - κ + 1 / 2) - 1) * (1 + (s : ℂ)) ^ (-(μ - κ + 1 / 2 + (ϖ - μ + 1 / 2)))) := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun s hs => ?_)
      rw [integral_whKer_t κ μ ϖ hz hs]
      congr 3; ring
    rw [hcongr, integral_const_mul, hbeta]
    have : μ - κ + 1 / 2 + (ϖ - μ + 1 / 2) = ϖ + 1 - κ := by ring
    rw [this]
    generalize Complex.Gamma (μ - κ + 1 / 2) = A at hGa ⊢
    generalize Complex.Gamma (ϖ + μ + 1 / 2) = B
    generalize Complex.Gamma (ϖ - μ + 1 / 2) = C
    generalize Complex.Gamma (ϖ + 1 - κ) = D
    field_simp

/-- Mellin transform of a Gaussian: `∫₀^∞ y^{s-1} e^{-c y²} dy = ½ c^{-s/2} Γ(s/2)`. -/
lemma gauss_mellin {c : ℝ} (hc : 0 < c) {s : ℂ} (hs : 0 < s.re) :
    ∫ y in Ioi (0 : ℝ), (y : ℂ) ^ (s - 1) * Complex.exp (-((c * y ^ 2 : ℝ) : ℂ)) =
      (1 / 2 : ℂ) * ((1 / c : ℝ) : ℂ) ^ (s / 2) * Complex.Gamma (s / 2) := by
  have h := mellin_comp_rpow (fun u : ℝ => Complex.exp (-((c * u : ℝ) : ℂ))) s 2
  have hm : mellin (fun u : ℝ => Complex.exp (-((c * u : ℝ) : ℂ))) (s / ((2 : ℝ) : ℂ)) =
      ((1 / c : ℝ) : ℂ) ^ (s / 2) * Complex.Gamma (s / 2) := by
    unfold mellin
    simp only [smul_eq_mul]
    have := Complex.integral_cpow_mul_exp_neg_mul_Ioi (a := s / 2) (r := c) (by simpa using hs) hc
    push_cast at this ⊢
    simpa using this
  rw [hm] at h
  unfold mellin at h
  simp only [smul_eq_mul] at h
  have e : ∀ y ∈ Ioi (0 : ℝ), (y : ℂ) ^ (s - 1) * Complex.exp (-((c * y ^ 2 : ℝ) : ℂ)) =
      (y : ℂ) ^ (s - 1) * Complex.exp (-((c * (y ^ (2 : ℝ)) : ℝ) : ℂ)) := by
    intro y hy; simp [Real.rpow_two]
  rw [setIntegral_congr_fun measurableSet_Ioi e, h]
  simp
  ring

lemma gauss_integrable {c : ℝ} (hc : 0 < c) {s : ℂ} (hs : 0 < s.re) :
    Integrable (fun y : ℝ => (y : ℂ) ^ (s - 1) * Complex.exp (-((c * y ^ 2 : ℝ) : ℂ))) (volume.restrict (Ioi 0)) := by
  have hm : AEStronglyMeasurable (fun y : ℝ => (y : ℂ) ^ (s - 1) * Complex.exp (-((c * y ^ 2 : ℝ) : ℂ)))
      (volume.restrict (Ioi 0)) := by fun_prop
  rw [← integrable_norm_iff hm]
  have h := gauss_mellin hc (s := (s.re : ℂ)) (by simpa using hs)
  have hne : (1 / 2 : ℂ) * ((1 / c : ℝ) : ℂ) ^ ((s.re : ℂ) / 2) * Complex.Gamma ((s.re : ℂ) / 2) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) (Complex.Gamma_ne_zero_of_re_pos (by simpa using hs))
    rw [Ne, Complex.cpow_eq_zero_iff]
    simp [hc.ne']
  rw [← h] at hne
  have hI : Integrable (fun y : ℝ => (y : ℂ) ^ ((s.re : ℂ) - 1) * Complex.exp (-((c * y ^ 2 : ℝ) : ℂ)))
      (volume.restrict (Ioi 0)) := by
    by_contra hh; exact hne (integral_undef hh)
  refine (integrable_norm_iff hI.1).2 hI |>.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hy : 0 < y := hy
  simp only [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy, Complex.norm_exp]
  simp

/-- The `y`-independent part of `shimWeight`. -/
def shimA (v : ℝ) : ℝ := Real.sqrt v * Real.exp (-2 * Real.pi * v) / v ^ 2

lemma shimWeight_eq (y v : ℝ) :
    shimWeight y v = shimA v * Real.exp (-(Real.pi / (4 * v) * y ^ 2)) := by
  unfold shimWeight shimA
  rw [show -Real.pi * y ^ 2 / (4 * v) = -(Real.pi / (4 * v) * y ^ 2) by ring]; ring

/-- `v^{-1/4} W_{1/4, μ}(4πv)` (complex-valued; `Wh = Re Wc`). -/
def Wc (μ : ℂ) (v : ℝ) : ℂ := (v : ℂ) ^ (-(1 / 4 : ℂ)) * whittakerW (1 / 4) μ (4 * Real.pi * v)

lemma Wh_eq_re (lam : ℝ) (v : ℝ) : Wh lam v = (Wc (whitIndex lam) v).re := rfl

/-- Integrand in `(v, y)` of the Mellin transform of `y ↦ 2y∫ shimWeight(y,v) Wc(v) dv`. -/
def PhiK (s μ : ℂ) (p : ℝ × ℝ) : ℂ :=
  (p.2 : ℂ) ^ (s - 1) * (2 * (p.2 : ℂ) * (shimWeight p.2 p.1 : ℂ) * Wc μ p.1)

lemma PhiK_eq (s μ : ℂ) {v y : ℝ} (hy : 0 < y) :
    PhiK s μ (v, y) = (2 * (shimA v : ℂ) * Wc μ v) *
      ((y : ℂ) ^ (s + 1 - 1) * Complex.exp (-((Real.pi / (4 * v) * y ^ 2 : ℝ) : ℂ))) := by
  have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have : (y : ℂ) ^ (s + 1 - 1) = (y : ℂ) ^ (s - 1) * (y : ℂ) := by
    rw [show s + 1 - 1 = (s - 1) + 1 by ring, Complex.cpow_add _ _ hyC, Complex.cpow_one]
  rw [this]
  unfold PhiK
  simp only [shimWeight_eq]
  push_cast
  ring

/-- `e^{-t/2} W_{1/4,μ}(t)`. -/
def Mf (μ : ℂ) (t : ℝ) : ℂ := Complex.exp (-(t : ℂ) / 2) * whittakerW (1 / 4) μ t

lemma shimA_Wc_identity (s μ : ℂ) {v : ℝ} (hv : 0 < v) :
    (2 * (shimA v : ℂ) * Wc μ v) * ((1 / 2 : ℂ) * ((4 * v / Real.pi : ℝ) : ℂ) ^ ((s + 1) / 2) *
        Complex.Gamma ((s + 1) / 2)) =
      Complex.Gamma ((s + 1) / 2) * ((4 / Real.pi : ℝ) : ℂ) ^ ((s + 1) / 2) *
        ((v : ℂ) ^ (s / 2 - 1 / 4 - 1) * Mf μ (4 * Real.pi * v)) := by
  have hvC : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have hsq : ((Real.sqrt v : ℝ) : ℂ) = (v : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hv.le]; push_cast; rfl
  have h4 : ((4 * v / Real.pi : ℝ) : ℂ) ^ ((s + 1) / 2) =
      ((4 / Real.pi : ℝ) : ℂ) ^ ((s + 1) / 2) * (v : ℂ) ^ ((s + 1) / 2) := by
    rw [show 4 * v / Real.pi = 4 / Real.pi * v by ring, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (by positivity) hv.le]
  have hv2 : (v : ℂ) ^ 2 = (v : ℂ) ^ (2 : ℂ) := by rw [Complex.cpow_ofNat]
  have hkey : (v : ℂ) ^ (1 / 2 : ℂ) * ((v : ℂ) ^ (2 : ℂ))⁻¹ * (v : ℂ) ^ ((s + 1) / 2) *
      (v : ℂ) ^ (-(1 / 4 : ℂ)) = (v : ℂ) ^ (s / 2 - 1 / 4 - 1) := by
    rw [← Complex.cpow_neg, ← Complex.cpow_add _ _ hvC, ← Complex.cpow_add _ _ hvC,
      ← Complex.cpow_add _ _ hvC]
    congr 1; ring
  have hex : Complex.exp (-2 * (Real.pi : ℂ) * (v : ℂ)) = Complex.exp (-(4 * (Real.pi : ℂ) * (v : ℂ)) / 2) := by
    congr 1; ring
  rw [h4]
  unfold shimA Wc Mf
  push_cast
  rw [hsq, ← hkey, hv2, hex]
  ring

lemma gauss_norm_eq {c : ℝ} (hc : 0 < c) {σ : ℝ} (hσ : 0 < σ + 1) :
    ∫ y in Ioi (0 : ℝ), ‖(y : ℂ) ^ ((σ : ℂ) + 1 - 1) * Complex.exp (-((c * y ^ 2 : ℝ) : ℂ))‖ =
      ‖(1 / 2 : ℂ) * ((1 / c : ℝ) : ℂ) ^ (((σ : ℂ) + 1) / 2) * Complex.Gamma (((σ : ℂ) + 1) / 2)‖ := by
  have e : ∀ y ∈ Ioi (0 : ℝ), ‖(y : ℂ) ^ ((σ : ℂ) + 1 - 1) * Complex.exp (-((c * y ^ 2 : ℝ) : ℂ))‖ =
      y ^ σ * Real.exp (-c * y ^ (2 : ℝ)) := by
    intro y hy
    have hy : 0 < y := hy
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy, Complex.norm_exp]
    have h1 : ((σ : ℂ) + 1 - 1).re = σ := by simp
    have h2 : (-(((c * y ^ 2 : ℝ)) : ℂ)).re = -c * y ^ (2 : ℝ) := by
      rw [Real.rpow_two]; simp only [Complex.neg_re, Complex.ofReal_re]; ring
    rw [h1, h2]
  rw [setIntegral_congr_fun measurableSet_Ioi e,
    _root_.integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := σ) (b := c) (by norm_num) (by linarith) hc]
  have hG : Complex.Gamma (((σ : ℂ) + 1) / 2) = ((Real.Gamma ((σ + 1) / 2) : ℝ) : ℂ) := by
    rw [show ((σ : ℂ) + 1) / 2 = (((σ + 1) / 2 : ℝ) : ℂ) by push_cast; ring]
    exact Complex.Gamma_ofReal _
  rw [hG, norm_mul, norm_mul, Complex.norm_real, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
  have hGp : 0 < Real.Gamma ((σ + 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
  rw [Real.norm_of_nonneg hGp.le]
  have : (((σ : ℂ) + 1) / 2).re = (σ + 1) / 2 := by simp
  rw [this, one_div c, Real.inv_rpow hc.le, ← Real.rpow_neg hc.le]
  have : -(σ + 1) / 2 = -((σ + 1) / 2) := by ring
  rw [this]
  have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [h12]; ring

lemma measurable_whittakerW (κ μ : ℂ) : Measurable (whittakerW κ μ) := by
  unfold whittakerW
  refine Measurable.mul (by fun_prop) ?_
  have : StronglyMeasurable (fun t : ℝ => ∫ s in Ioi (0 : ℝ),
      Complex.exp (-(t : ℂ) * s) * (s : ℂ) ^ (μ - κ - 1 / 2) * (1 + (s : ℂ)) ^ (μ + κ - 1 / 2)) := by
    refine StronglyMeasurable.integral_prod_right (f := fun t s : ℝ =>
      Complex.exp (-(t : ℂ) * s) * (s : ℂ) ^ (μ - κ - 1 / 2) * (1 + (s : ℂ)) ^ (μ + κ - 1 / 2)) ?_
    refine Measurable.stronglyMeasurable ?_
    fun_prop
  exact this.measurable

lemma measurable_Wc (μ : ℂ) : Measurable (Wc μ) := by
  unfold Wc
  have := measurable_whittakerW (1 / 4) μ
  fun_prop

lemma measurable_PhiK (s μ : ℂ) : Measurable (PhiK s μ) := by
  have := measurable_Wc μ
  unfold PhiK shimWeight
  fun_prop

/-- Integrability of `v ↦ v^{ϖ-1} Mf(4πv)` for real `ϖ = σ/2 - 1/4`. -/
lemma integrableOn_vMf (μ : ℂ) (σ : ℝ) (hμ0 : 0 ≤ μ.re) (hμ1 : μ.re ≤ 1 / 4) (hσ : 1 / 2 < σ) :
    IntegrableOn (fun v : ℝ => (v : ℂ) ^ ((σ : ℂ) / 2 - 1 / 4 - 1) * Mf μ (4 * Real.pi * v)) (Ioi 0) := by
  have h := (whittakerW_mellin (1 / 4) μ ((σ : ℂ) / 2 - 1 / 4) (by simp; linarith) (by simp; linarith)
    (by simp; linarith)).1
  have h2 : MellinConvergent (Mf μ) ((σ : ℂ) / 2 - 1 / 4) := by
    simpa only [MellinConvergent, smul_eq_mul, Mf] using h
  have h3 := (MellinConvergent.comp_mul_left (f := Mf μ) (s := (σ : ℂ) / 2 - 1 / 4)
    (a := 4 * Real.pi) (by positivity)).2 h2
  simpa only [MellinConvergent, smul_eq_mul] using h3

lemma integral_norm_PhiK_y (s μ : ℂ) (hs : 0 < s.re + 1) {v : ℝ} (hv : 0 < v) :
    ∫ y in Ioi (0 : ℝ), ‖PhiK s μ (v, y)‖ =
      ‖Complex.Gamma ((s.re + 1 : ℝ) / 2) * ((4 / Real.pi : ℝ) : ℂ) ^ (((s.re : ℂ) + 1) / 2) *
        ((v : ℂ) ^ ((s.re : ℂ) / 2 - 1 / 4 - 1) * Mf μ (4 * Real.pi * v))‖ := by
  have hc : 0 < Real.pi / (4 * v) := by positivity
  have e : ∀ y ∈ Ioi (0 : ℝ), ‖PhiK s μ (v, y)‖ = ‖2 * (shimA v : ℂ) * Wc μ v‖ *
      ‖(y : ℂ) ^ ((s.re : ℂ) + 1 - 1) * Complex.exp (-((Real.pi / (4 * v) * y ^ 2 : ℝ) : ℂ))‖ := by
    intro y hy
    have hy : 0 < y := hy
    have hn : ‖(y : ℂ) ^ (s + 1 - 1) * Complex.exp (-((Real.pi / (4 * v) * y ^ 2 : ℝ) : ℂ))‖ =
        ‖(y : ℂ) ^ ((s.re : ℂ) + 1 - 1) * Complex.exp (-((Real.pi / (4 * v) * y ^ 2 : ℝ) : ℂ))‖ := by
      simp only [norm_mul]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy, Complex.norm_cpow_eq_rpow_re_of_pos hy]
      simp
    rw [PhiK_eq s μ hy, norm_mul, hn]
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul, gauss_norm_eq hc (σ := s.re) hs]
  rw [← norm_mul]
  have := shimA_Wc_identity (s.re : ℂ) μ hv
  have h1 : (1 / (Real.pi / (4 * v)) : ℝ) = 4 * v / Real.pi := by field_simp
  rw [h1, this]
  have hG : Complex.Gamma (((s.re : ℂ) + 1) / 2) = Complex.Gamma ((s.re + 1 : ℝ) / 2) := by
    congr 1; push_cast; ring
  rw [hG]

theorem integrable_PhiK (s μ : ℂ) (hμ0 : 0 ≤ μ.re) (hμ1 : μ.re ≤ 1 / 4) (hs : 1 / 2 < s.re) :
    Integrable (PhiK s μ) ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  rw [integrable_prod_iff (measurable_PhiK s μ).aestronglyMeasurable]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv : 0 < v := hv
    have hc : 0 < Real.pi / (4 * v) := by positivity
    have h := (gauss_integrable hc (s := s + 1) (by simp; linarith)).const_mul
      (2 * (shimA v : ℂ) * Wc μ v)
    refine h.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact (PhiK_eq s μ hy).symm
  · have h := ((integrableOn_vMf μ s.re hμ0 hμ1 hs).const_mul
      (Complex.Gamma ((s.re + 1 : ℝ) / 2) * ((4 / Real.pi : ℝ) : ℂ) ^ (((s.re : ℂ) + 1) / 2))).norm
    refine IntegrableOn.congr_fun h (fun v hv => ?_) measurableSet_Ioi
    have hv : 0 < v := hv
    exact (integral_norm_PhiK_y s μ (by linarith) hv).symm

/-- `y ↦ 2y ∫₀^∞ shimWeight(y,v) Wc(v) dv`. -/
def F1 (μ : ℂ) (y : ℝ) : ℂ := 2 * (y : ℂ) * ∫ v in Ioi (0 : ℝ), (shimWeight y v : ℂ) * Wc μ v

/-- **Mellin transform of the unfolded Shimura integral.** -/
theorem mellin_F1 (s μ : ℂ) (hμ0 : 0 ≤ μ.re) (hμ1 : μ.re ≤ 1 / 4) (hs : 1 / 2 < s.re) :
    MellinConvergent (F1 μ) s ∧
      mellin (F1 μ) s = ((4 / Real.pi : ℝ) : ℂ) ^ ((s + 1) / 2) * ((4 * Real.pi : ℝ) : ℂ) ^ (-(s / 2 - 1 / 4)) *
        (Complex.Gamma (s / 2 - 1 / 4 + μ + 1 / 2) * Complex.Gamma (s / 2 - 1 / 4 - μ + 1 / 2)) := by
  have hint := integrable_PhiK s μ hμ0 hμ1 hs
  have hsw := hint.swap
  have hrow : ∀ y ∈ Ioi (0 : ℝ), (y : ℂ) ^ (s - 1) • F1 μ y = ∫ v in Ioi (0 : ℝ), PhiK s μ (v, y) := by
    intro y hy
    unfold F1 PhiK
    rw [smul_eq_mul, ← integral_const_mul, ← integral_const_mul]
    congr 1
    funext v
    push_cast
    ring
  refine ⟨?_, ?_⟩
  · have := hsw.integral_prod_left
    refine IntegrableOn.congr_fun this (fun y hy => (hrow y hy).symm) measurableSet_Ioi
  · unfold mellin
    rw [setIntegral_congr_fun measurableSet_Ioi hrow]
    rw [integral_integral_swap (f := fun y v => PhiK s μ (v, y)) hsw]
    have hy : ∀ v ∈ Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ), PhiK s μ (v, y) =
        (Complex.Gamma ((s + 1) / 2) * ((4 / Real.pi : ℝ) : ℂ) ^ ((s + 1) / 2)) *
          ((v : ℂ) ^ (s / 2 - 1 / 4 - 1) * Mf μ (4 * Real.pi * v)) := by
      intro v hv
      have hv : 0 < v := hv
      have hc : 0 < Real.pi / (4 * v) := by positivity
      have e : ∀ y ∈ Ioi (0 : ℝ), PhiK s μ (v, y) = (2 * (shimA v : ℂ) * Wc μ v) *
          ((y : ℂ) ^ (s + 1 - 1) * Complex.exp (-((Real.pi / (4 * v) * y ^ 2 : ℝ) : ℂ))) :=
        fun y hy => PhiK_eq s μ hy
      rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
        gauss_mellin hc (s := s + 1) (by simp; linarith)]
      have h1 : (1 / (Real.pi / (4 * v)) : ℝ) = 4 * v / Real.pi := by field_simp
      rw [h1, ← shimA_Wc_identity s μ hv]
    rw [setIntegral_congr_fun measurableSet_Ioi hy, integral_const_mul]
    have hm := mellin_comp_mul_left (Mf μ) (s / 2 - 1 / 4) (a := 4 * Real.pi) (by positivity)
    unfold mellin at hm
    simp only [smul_eq_mul] at hm
    rw [hm]
    have hM := (whittakerW_mellin (1 / 4) μ (s / 2 - 1 / 4) (by simp; linarith) (by simp; linarith)
      (by simp; linarith)).2
    have hM' : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s / 2 - 1 / 4 - 1) * Mf μ t =
        Complex.Gamma (s / 2 - 1 / 4 + μ + 1 / 2) * Complex.Gamma (s / 2 - 1 / 4 - μ + 1 / 2) /
          Complex.Gamma (s / 2 - 1 / 4 + 1 - 1 / 4) := hM
    rw [hM']
    have hG : Complex.Gamma ((s + 1) / 2) = Complex.Gamma (s / 2 - 1 / 4 + 1 - 1 / 4) := by
      congr 1; ring
    have hne : Complex.Gamma (s / 2 - 1 / 4 + 1 - 1 / 4) ≠ 0 := by
      rw [← hG]; exact Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
    rw [hG]
    generalize Complex.Gamma (s / 2 - 1 / 4 + 1 - 1 / 4) = D at hne ⊢
    generalize Complex.Gamma (s / 2 - 1 / 4 + μ + 1 / 2) = B
    generalize Complex.Gamma (s / 2 - 1 / 4 - μ + 1 / 2) = C
    field_simp

open scoped ComplexOrder in
/-- Properties of the spectral parameter `ν = √(1/4 - λ)`, `λ > 0`: `0 ≤ Re ν ≤ 1/2` and `ν̄ = ±ν`. -/
lemma nu_facts (lam : ℝ) (hlam : 0 < lam) :
    0 ≤ (Complex.sqrt (1 / 4 - (lam : ℂ))).re ∧ (Complex.sqrt (1 / 4 - (lam : ℂ))).re ≤ 1 / 2 ∧
      (starRingEnd ℂ (Complex.sqrt (1 / 4 - (lam : ℂ))) = Complex.sqrt (1 / 4 - (lam : ℂ)) ∨
        starRingEnd ℂ (Complex.sqrt (1 / 4 - (lam : ℂ))) = -Complex.sqrt (1 / 4 - (lam : ℂ))) := by
  rcases le_or_gt lam (1 / 4) with h | h
  · have h0 : (0 : ℂ) ≤ 1 / 4 - (lam : ℂ) := by
      rw [Complex.le_def]; constructor <;> norm_num <;> linarith
    have e := Complex.sqrt_of_nonneg h0
    have hre : (1 / 4 - (lam : ℂ)).re = 1 / 4 - lam := by simp
    rw [hre] at e
    rw [e]
    refine ⟨by simp, ?_, Or.inl (by simp)⟩
    simp only [Complex.ofReal_re]
    rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  · have h0 : (0 : ℂ) ≤ (lam : ℂ) - 1 / 4 := by
      rw [Complex.le_def]; constructor <;> norm_num <;> linarith
    have e : 1 / 4 - (lam : ℂ) = -((lam : ℂ) - 1 / 4) := by ring
    rw [e, Complex.sqrt_neg_of_nonneg h0, Complex.sqrt_of_nonneg h0]
    refine ⟨by simp, by simp, Or.inr ?_⟩
    simp

lemma profile_im_eq_zero (lam : ℝ) (hlam : 0 < lam) (y : ℝ) :
    (OriginalPoincareBessel.profile (Complex.sqrt (1 / 4 - (lam : ℂ))) 1 y).im = 0 := by
  unfold OriginalPoincareBessel.profile
  obtain ⟨-, -, hc⟩ := nu_facts lam hlam
  set ν := Complex.sqrt (1 / 4 - (lam : ℂ))
  have hK : ∀ x : ℝ, (BesselK.K ν x).im = 0 := by
    intro x
    have : starRingEnd ℂ (BesselK.K ν x) = BesselK.K ν x := by
      rw [← BesselK.K_conj]
      rcases hc with h | h
      · rw [h]
      · rw [h, BesselK.K_neg_order]
    exact Complex.conj_eq_iff_im.1 this
  simp [hK]

lemma profile_mellin_integrand (ν s : ℂ) {y : ℝ} (hy : 0 < y) :
    (y : ℂ) ^ (s - 1) • OriginalPoincareBessel.profile ν 1 y =
      (y : ℂ) ^ (s + 1 / 2 - 1) * BesselK.K ν (2 * Real.pi * y) := by
  have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hsq : ((Real.sqrt y : ℝ) : ℂ) = (y : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hy.le]; push_cast; rfl
  unfold OriginalPoincareBessel.profile
  rw [smul_eq_mul, hsq, show s + 1 / 2 - 1 = (s - 1) + 1 / 2 by ring, Complex.cpow_add _ _ hyC]
  simp [mul_assoc]

/-- Mellin transform of the Bessel profile `√y K_ν(2πy)`. -/
theorem mellin_profile (ν s : ℂ) (h : |ν.re| < s.re + 1 / 2) :
    MellinConvergent (OriginalPoincareBessel.profile ν 1) s ∧
      mellin (OriginalPoincareBessel.profile ν 1) s =
        (2 : ℂ) ^ (s + 1 / 2 - 2) * ((2 * Real.pi : ℝ) : ℂ) ^ (-(s + 1 / 2)) *
          Complex.Gamma ((s + 1 / 2 + ν) / 2) * Complex.Gamma ((s + 1 / 2 - ν) / 2) := by
  have h' : |ν.re| < (s + 1 / 2).re := by simpa using h
  have ha : 0 < 2 * Real.pi := by positivity
  refine ⟨?_, ?_⟩
  · have := BesselKMellin.integrable h' ha
    refine IntegrableOn.congr_fun this (fun y hy => ?_) measurableSet_Ioi
    exact (profile_mellin_integrand ν s hy).symm
  · unfold mellin
    rw [setIntegral_congr_fun measurableSet_Ioi (fun y hy => profile_mellin_integrand ν s hy)]
    exact BesselKMellin.integral h' ha

/-- The constant `κ₀ = 2^{7/2} π^{1/4}`. -/
def kappa0 : ℝ := Real.exp (7 / 2 * Real.log 2 + 1 / 4 * Real.log Real.pi)

lemma kappa0_pos : 0 < kappa0 := Real.exp_pos _

lemma const_ratio (s : ℂ) :
    ((4 / Real.pi : ℝ) : ℂ) ^ ((s + 1) / 2) * ((4 * Real.pi : ℝ) : ℂ) ^ (-(s / 2 - 1 / 4)) =
      (kappa0 : ℂ) * ((2 : ℂ) ^ (s + 1 / 2 - 2) * ((2 * Real.pi : ℝ) : ℂ) ^ (-(s + 1 / 2))) := by
  have hπ : 0 < Real.pi := Real.pi_pos
  have l4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h1 : ((4 / Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (4 / Real.pi : ℝ) ≠ 0)
  have h2 : ((4 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (4 * Real.pi : ℝ) ≠ 0)
  have h3 : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  have h4 : (2 : ℂ) ≠ 0 := by norm_num
  rw [Complex.cpow_def_of_ne_zero h1, Complex.cpow_def_of_ne_zero h2, Complex.cpow_def_of_ne_zero h3,
    Complex.cpow_def_of_ne_zero h4, ← Complex.exp_add, ← Complex.exp_add, kappa0, Complex.ofReal_exp,
    ← Complex.exp_add]
  congr 1
  rw [← Complex.ofReal_log (by positivity), ← Complex.ofReal_log (by positivity),
    ← Complex.ofReal_log (by positivity), show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_log (by norm_num)]
  rw [Real.log_div (by norm_num) hπ.ne', Real.log_mul (by norm_num) hπ.ne', Real.log_mul (by norm_num) hπ.ne', l4]
  push_cast
  ring

lemma shimWeight_nonneg {y v : ℝ} (hv : 0 < v) : 0 ≤ shimWeight y v := by
  unfold shimWeight; positivity

lemma shimWeight_anti {y₁ y v : ℝ} (hv : 0 < v) (h1 : 0 ≤ y₁) (h : y₁ ≤ y) :
    shimWeight y v ≤ shimWeight y₁ v := by
  rw [shimWeight_eq, shimWeight_eq]
  have hA : 0 ≤ shimA v := by unfold shimA; positivity
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA
  have : y₁ ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ h1 h 2
  have hc : 0 < Real.pi / (4 * v) := by positivity
  nlinarith

lemma measurable_slice (μ : ℂ) (y : ℝ) : Measurable (fun v : ℝ => (shimWeight y v : ℂ) * Wc μ v) := by
  have := measurable_Wc μ
  unfold shimWeight
  fun_prop

/-- For each `y₀ > 0` there is `y₁ ∈ (0, y₀)` with integrable slice. -/
lemma exists_good_slice (μ : ℂ) (hμ0 : 0 ≤ μ.re) (hμ1 : μ.re ≤ 1 / 4) {y₀ : ℝ} (hy₀ : 0 < y₀) :
    ∃ y₁ ∈ Ioo 0 y₀, Integrable (fun v : ℝ => (shimWeight y₁ v : ℂ) * Wc μ v) (volume.restrict (Ioi 0)) := by
  have hint := integrable_PhiK 1 μ hμ0 hμ1 (by norm_num)
  have hae := hint.prod_left_ae
  have hae2 : ∀ᵐ y ∂(volume.restrict (Ioo 0 y₀)), Integrable (fun v => PhiK 1 μ (v, y))
      (volume.restrict (Ioi (0 : ℝ))) :=
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hae
  haveI : (ae (volume.restrict (Ioo 0 y₀))).NeBot := ae_restrict_neBot.2 (by simp [hy₀])
  have hmem : ∀ᵐ y ∂(volume.restrict (Ioo 0 y₀)), y ∈ Ioo 0 y₀ := ae_restrict_mem measurableSet_Ioo
  obtain ⟨y₁, h1, h2⟩ := (hae2.and hmem).exists
  refine ⟨y₁, h2, ?_⟩
  have hy1 : 0 < y₁ := h2.1
  have hc : ((y₁ : ℂ) ^ ((1 : ℂ) - 1) * (2 * (y₁ : ℂ)))⁻¹ ≠ 0 := by
    simp [hy1.ne']
  have := h1.const_mul ((y₁ : ℂ) ^ ((1 : ℂ) - 1) * (2 * (y₁ : ℂ)))⁻¹
  refine this.congr (Filter.Eventually.of_forall fun v => ?_)
  simp only [PhiK]
  have hne : (y₁ : ℂ) ^ ((1 : ℂ) - 1) * (2 * (y₁ : ℂ)) ≠ 0 := by simp [hy1.ne']
  have hyC : (y₁ : ℂ) ≠ 0 := by exact_mod_cast hy1.ne'
  simp only [sub_self, Complex.cpow_zero, one_mul]
  field_simp

/-- Slices are integrable for every `y > 0`. -/
lemma slice_integrable (μ : ℂ) (hμ0 : 0 ≤ μ.re) (hμ1 : μ.re ≤ 1 / 4) {y : ℝ} (hy : 0 < y) :
    Integrable (fun v : ℝ => (shimWeight y v : ℂ) * Wc μ v) (volume.restrict (Ioi 0)) := by
  obtain ⟨y₁, hy₁, hI⟩ := exists_good_slice μ hμ0 hμ1 hy
  refine hI.norm.mono' (measurable_slice μ y).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  have hv : 0 < v := hv
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (shimWeight_nonneg hv),
    Real.norm_of_nonneg (shimWeight_nonneg hv)]
  exact mul_le_mul_of_nonneg_right (shimWeight_anti hv hy₁.1.le hy₁.2.le) (norm_nonneg _)

lemma continuousAt_F1 (μ : ℂ) (hμ0 : 0 ≤ μ.re) (hμ1 : μ.re ≤ 1 / 4) {y₀ : ℝ} (hy₀ : 0 < y₀) :
    ContinuousAt (F1 μ) y₀ := by
  obtain ⟨y₁, hy₁, hI⟩ := exists_good_slice μ hμ0 hμ1 hy₀
  have hy1 : 0 < y₁ := hy₁.1
  have hcont : ContinuousOn (fun y : ℝ => ∫ v in Ioi (0 : ℝ), (shimWeight y v : ℂ) * Wc μ v) (Ici y₁) := by
    refine continuousOn_of_dominated (bound := fun v => ‖(shimWeight y₁ v : ℂ) * Wc μ v‖)
      (fun y _ => (measurable_slice μ y).aestronglyMeasurable) ?_ hI.norm ?_
    · intro y hy
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hv : 0 < v := hv
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (shimWeight_nonneg hv), Real.norm_of_nonneg (shimWeight_nonneg hv)]
      exact mul_le_mul_of_nonneg_right (shimWeight_anti hv hy1.le hy) (norm_nonneg _)
    · refine Filter.Eventually.of_forall fun v => ?_
      refine Continuous.continuousOn ?_
      refine Continuous.mul (Complex.continuous_ofReal.comp ?_) continuous_const
      unfold shimWeight
      fun_prop
  have : ContinuousOn (F1 μ) (Ici y₁) := by
    unfold F1
    exact (continuous_const.mul Complex.continuous_ofReal).continuousOn.mul hcont
  exact this.continuousAt (Ici_mem_nhds hy₁.2)

/-- Core identity: `F1 μ = κ₀ · √y K_ν(2πy)` for `ν = 2μ`, `0 ≤ Re μ ≤ 1/4`. -/
theorem F1_eq_profile (μ : ℂ) (hμ0 : 0 ≤ μ.re) (hμ1 : μ.re ≤ 1 / 4) {y : ℝ} (hy : 0 < y) :
    F1 μ y = (kappa0 : ℂ) * OriginalPoincareBessel.profile (2 * μ) 1 y := by
  set P := OriginalPoincareBessel.profile (2 * μ) 1 with hP
  have hF : ∀ s : ℂ, s.re = 1 → MellinConvergent (F1 μ) s ∧ mellin (F1 μ) s =
      ((4 / Real.pi : ℝ) : ℂ) ^ ((s + 1) / 2) * ((4 * Real.pi : ℝ) : ℂ) ^ (-(s / 2 - 1 / 4)) *
        (Complex.Gamma (s / 2 - 1 / 4 + μ + 1 / 2) * Complex.Gamma (s / 2 - 1 / 4 - μ + 1 / 2)) :=
    fun s hs => mellin_F1 s μ hμ0 hμ1 (by rw [hs]; norm_num)
  have hPm : ∀ s : ℂ, s.re = 1 → MellinConvergent P s ∧ mellin P s =
      (2 : ℂ) ^ (s + 1 / 2 - 2) * ((2 * Real.pi : ℝ) : ℂ) ^ (-(s + 1 / 2)) *
          Complex.Gamma ((s + 1 / 2 + 2 * μ) / 2) * Complex.Gamma ((s + 1 / 2 - 2 * μ) / 2) := by
    intro s hs
    refine mellin_profile (2 * μ) s ?_
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    rw [hs, abs_of_nonneg (by linarith)]; linarith
  have key : ∀ s : ℂ, s.re = 1 → MellinConvergent (fun y => F1 μ y - (kappa0 : ℂ) * P y) s ∧
      mellin (fun y => F1 μ y - (kappa0 : ℂ) * P y) s = 0 := by
    intro s hs
    obtain ⟨hF1, hF2⟩ := hF s hs
    obtain ⟨hP1, hP2⟩ := hPm s hs
    have hP1' : MellinConvergent (fun y => (kappa0 : ℂ) * P y) s := by
      simpa only [smul_eq_mul] using hP1.const_smul (kappa0 : ℂ)
    refine ⟨?_, ?_⟩
    · simp only [MellinConvergent, smul_sub] at hF1 hP1' ⊢
      exact IntegrableOn.sub hF1 hP1'
    · have : mellin (fun y => F1 μ y - (kappa0 : ℂ) * P y) s = mellin (F1 μ) s - (kappa0 : ℂ) * mellin P s := by
        have hF1' : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) * F1 μ t) (Ioi 0) := by
          simpa [MellinConvergent] using hF1
        have hP1'' : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) * ((kappa0 : ℂ) * P t)) (Ioi 0) := by
          simpa [MellinConvergent] using hP1'
        unfold mellin
        simp only [smul_eq_mul, mul_sub]
        rw [integral_sub hF1' hP1'', ← integral_const_mul]
        congr 2
        funext t
        ring
      rw [this, hF2, hP2, const_ratio s]
      have e1 : s / 2 - 1 / 4 + μ + 1 / 2 = (s + 1 / 2 + 2 * μ) / 2 := by ring
      have e2 : s / 2 - 1 / 4 - μ + 1 / 2 = (s + 1 / 2 - 2 * μ) / 2 := by ring
      rw [e1, e2]; ring
  have hcont : ContinuousAt (fun y => F1 μ y - (kappa0 : ℂ) * P y) y := by
    refine (continuousAt_F1 μ hμ0 hμ1 hy).sub (continuousAt_const.mul ?_)
    exact (OriginalPoincareBessel.continuousOn_profile (2 * μ) (n := 1) one_ne_zero).continuousAt
      (Ioi_mem_nhds hy)
  have := eq_zero_of_mellin_eq_zero 1 (fun y => F1 μ y - (kappa0 : ℂ) * P y) hy
    (by simpa using (key 1 (by simp)).1) (fun t => (key _ (by simp)).2) hcont
  exact sub_eq_zero.1 this

/-- **S4b (Mellin identity).** `2y∫₀^∞ shimWeight(y,v) Wh(v) dv = κ₁ · √y K_ν(2πy)`, `κ₁ = 2^{7/2}π^{1/4} > 0`. -/
theorem Wh_mellin (lam : ℝ) (hlam : 0 < lam) :
    ∃ κ₁ : ℝ, 0 < κ₁ ∧ ∀ y : ℝ, 0 < y →
      2 * (y : ℂ) * ∫ v in Ioi (0 : ℝ), ((shimWeight y v * Wh lam v : ℝ) : ℂ) =
        (κ₁ : ℂ) * OriginalPoincareBessel.profile (Complex.sqrt (1 / 4 - (lam : ℂ))) 1 y := by
  obtain ⟨h0, h1, -⟩ := nu_facts lam hlam
  set ν := Complex.sqrt (1 / 4 - (lam : ℂ)) with hν
  have hμ : whitIndex lam = ν / 2 := rfl
  have hμ0 : 0 ≤ (ν / 2).re := by simp; linarith
  have hμ1 : (ν / 2).re ≤ 1 / 4 := by simp; linarith
  refine ⟨kappa0, kappa0_pos, fun y hy => ?_⟩
  have hF := F1_eq_profile (ν / 2) hμ0 hμ1 hy
  rw [show 2 * (ν / 2) = ν by ring] at hF
  have hint := slice_integrable (ν / 2) hμ0 hμ1 hy
  set I := ∫ v in Ioi (0 : ℝ), (shimWeight y v : ℂ) * Wc (ν / 2) v with hI
  have hF1 : F1 (ν / 2) y = (((2 * y : ℝ)) : ℂ) * I := by
    unfold F1; rw [← hI]; push_cast; rfl
  have hIm : (F1 (ν / 2) y).im = 0 := by
    rw [hF, Complex.im_ofReal_mul, profile_im_eq_zero lam hlam y, mul_zero]
  have him : I.im = 0 := by
    rw [hF1, Complex.im_ofReal_mul] at hIm
    rcases mul_eq_zero.1 hIm with h | h
    · exfalso; linarith
    · exact h
  have hre : ∫ v in Ioi (0 : ℝ), shimWeight y v * Wh lam v = I.re := by
    have h := integral_re hint
    simp only [RCLike.re_to_complex] at h
    rw [hI, ← h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    simp only
    rw [Complex.re_ofReal_mul]; rfl
  have hI' : I = ((I.re : ℝ) : ℂ) := Complex.ext (by simp) (by simpa using him)
  rw [integral_complex_ofReal, hre, ← hI', ← hF, hF1]
  push_cast; rfl

end DirichletWeylBound.POS.Unit.Xi
