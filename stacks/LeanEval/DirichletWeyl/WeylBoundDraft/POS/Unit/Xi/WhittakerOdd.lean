module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.Whittaker
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.WhittakerODE
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.WhittakerMellin
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.WhittakerPos
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.Shim1Strip
public import Mathlib.Analysis.Calculus.Deriv.Prod

set_option maxSynthPendingDepth 3

/-!
# The odd Whittaker function `WhO` and its Mellin transform (O1b)

For the odd parity the theta kernel has weight `-1/2` (signature `(2,1)` plus a degree-one polynomial in the negative
line), so `Ξ_odd(projectU θ*F, ·)` solves the Whittaker ODE of weight `k = -1/2`:
`-v² a'' + (4π²v² + πv) a + (v/2) a' = (λ/4 + 1/2) a`, whose decaying solution is
`WhO_λ(v) = Re (v^{1/4} W_{-1/4, μ}(4πv))`, `μ = √(1/4 − λ)/2` (note `(k/2 − 1/2)² − μ² = 9/16 − μ² = λ/4 + 1/2`).

* `shimWeightOdd`: the odd unfolding weight `e^{−2πv} e^{−πy²/(4v)} / v^{5/2}`;
* `WhO_pos`: positivity for large `v`;
* `WhO_mellin`: `y² ∫ shimWeightOdd(y,v) WhO(v) dv = κ₁ √y K_ν(2πy)` (Mellin: `Γ(s/2+1/4±μ)`, the factor `Γ(s/2+1)`
  from the `y`-Gaussian cancels the denominator `Γ(ϖ+1−κ)` of `whittakerW_mellin`);
* `ode_uniqueO`: uniqueness of the decaying solution for the weight `-1/2` operator `whOpO`.
-/

@[expose] public section

noncomputable section

namespace DirichletWeylBound.POS.Unit.Xi

open MeasureTheory Set Filter Topology Complex

/-- The `y`-independent part of `shimWeightOdd`. -/
def shimAO (v : ℝ) : ℝ := Real.exp (-2 * Real.pi * v) / (v ^ 2 * Real.sqrt v)

lemma shimWeightOdd_eq (y v : ℝ) :
    shimWeightOdd y v = shimAO v * Real.exp (-(Real.pi / (4 * v) * y ^ 2)) := by
  unfold shimWeightOdd shimAO
  rw [show -Real.pi * y ^ 2 / (4 * v) = -(Real.pi / (4 * v) * y ^ 2) by ring]; ring

lemma shimWeightOdd_nonneg {y v : ℝ} (hv : 0 < v) : 0 ≤ shimWeightOdd y v := by
  unfold shimWeightOdd; positivity

lemma shimWeightOdd_anti {y₁ y v : ℝ} (hv : 0 < v) (h1 : 0 ≤ y₁) (h : y₁ ≤ y) :
    shimWeightOdd y v ≤ shimWeightOdd y₁ v := by
  rw [shimWeightOdd_eq, shimWeightOdd_eq]
  have hA : 0 ≤ shimAO v := by unfold shimAO; positivity
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA
  have : y₁ ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ h1 h 2
  have hc : 0 < Real.pi / (4 * v) := by positivity
  nlinarith

/-- `v^{1/4} W_{-1/4, μ}(4πv)` (complex-valued; `WhO = Re WcO`). -/
def WcO (μ : ℂ) (v : ℝ) : ℂ := (v : ℂ) ^ (1 / 4 : ℂ) * whittakerW (-(1 / 4)) μ (4 * Real.pi * v)

/-- **The odd Whittaker function** `WhO_λ(v) = Re (v^{1/4} W_{-1/4, μ}(4πv))`. -/
def WhO (lam : ℝ) (v : ℝ) : ℝ := (WcO (whitIndex lam) v).re

/-! ### Positivity -/

/-- `∫₀^∞ e^{-r} r^{μ-1/4} (1 + r/t)^{μ-3/4} dr`. -/
def wJ2 (μ : ℂ) (t : ℝ) : ℂ :=
  ∫ r in Ioi (0 : ℝ), Complex.exp (-(r : ℂ)) * (r : ℂ) ^ (μ - 1 / 4) * (1 + (r : ℂ) / (t : ℂ)) ^ (μ - 3 / 4)

lemma wJ2_scaling (μ : ℂ) {t : ℝ} (ht : 0 < t) :
    ∫ s in Ioi (0 : ℝ), Complex.exp (-(t : ℂ) * s) * (s : ℂ) ^ (μ - 1 / 4) * (1 + (s : ℂ)) ^ (μ - 3 / 4) =
      (t : ℂ) ^ (-(μ + 3 / 4)) * wJ2 μ t := by
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have h := integral_comp_mul_left_Ioi
    (fun r : ℝ => Complex.exp (-(r : ℂ)) * (((r / t : ℝ)) : ℂ) ^ (μ - 1 / 4) *
      (1 + ((r / t : ℝ) : ℂ)) ^ (μ - 3 / 4)) 0 ht
  have e1 : ∀ x : ℝ, (fun r : ℝ => Complex.exp (-(r : ℂ)) * (((r / t : ℝ)) : ℂ) ^ (μ - 1 / 4) *
      (1 + ((r / t : ℝ) : ℂ)) ^ (μ - 3 / 4)) (t * x) =
      Complex.exp (-(t : ℂ) * x) * (x : ℂ) ^ (μ - 1 / 4) * (1 + (x : ℂ)) ^ (μ - 3 / 4) := by
    intro x
    simp only
    rw [show t * x / t = x by field_simp]
    push_cast; ring_nf
  simp only [e1] at h
  rw [h, mul_zero]
  have e2 : ∀ r ∈ Ioi (0 : ℝ), Complex.exp (-(r : ℂ)) * (((r / t : ℝ)) : ℂ) ^ (μ - 1 / 4) *
      (1 + ((r / t : ℝ) : ℂ)) ^ (μ - 3 / 4) =
      ((t : ℂ) ^ (μ - 1 / 4))⁻¹ * (Complex.exp (-(r : ℂ)) * (r : ℂ) ^ (μ - 1 / 4) *
        (1 + (r : ℂ) / (t : ℂ)) ^ (μ - 3 / 4)) := by
    intro r hr
    have hr : 0 < r := hr
    rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hr.le ht.le]
    push_cast
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi e2, integral_const_mul]
  unfold wJ2
  have h3 : (t : ℂ) ^ (-(μ + 3 / 4)) = (t : ℂ)⁻¹ * ((t : ℂ) ^ (μ - 1 / 4))⁻¹ := by
    rw [← Complex.cpow_neg, ← Complex.cpow_neg_one, ← Complex.cpow_add _ _ htC]
    congr 1; ring
  rw [Complex.real_smul, h3]
  push_cast
  ring

lemma whittakerW_mquarter_eq (μ : ℂ) {t : ℝ} (ht : 0 < t) :
    whittakerW (-(1 / 4)) μ t =
      (t : ℂ) ^ (-(1 / 4) : ℂ) * Complex.exp (-(t : ℂ) / 2) * wJ2 μ t / Complex.Gamma (μ + 3 / 4) := by
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  unfold whittakerW
  rw [show μ - -(1 / 4 : ℂ) + 1 / 2 = μ + 3 / 4 by ring, show μ - -(1 / 4 : ℂ) - 1 / 2 = μ - 1 / 4 by ring,
    show μ + -(1 / 4 : ℂ) - 1 / 2 = μ - 3 / 4 by ring, wJ2_scaling μ ht]
  have : (t : ℂ) ^ (μ + 1 / 2) * (t : ℂ) ^ (-(μ + 3 / 4)) = (t : ℂ) ^ (-(1 / 4) : ℂ) := by
    rw [← Complex.cpow_add _ _ htC]; congr 1; ring
  rw [← this]; ring

lemma tendsto_wJ2 (μ : ℂ) (ha : 0 < (μ + 3 / 4).re) (hb : μ.re ≤ 3 / 4) :
    Tendsto (wJ2 μ) atTop (𝓝 (Complex.Gamma (μ + 3 / 4))) := by
  have hint := Complex.GammaIntegral_convergent ha
  have hexp : μ + 3 / 4 - 1 = μ - 1 / 4 := by ring
  have hint' : Integrable (fun r : ℝ => Complex.exp (-(r : ℂ)) * (r : ℂ) ^ (μ - 1 / 4))
      (volume.restrict (Ioi 0)) := by
    refine hint.congr (Filter.Eventually.of_forall fun r => ?_)
    simp [Complex.ofReal_exp, hexp]
  have hG : Complex.Gamma (μ + 3 / 4) =
      ∫ r in Ioi (0 : ℝ), Complex.exp (-(r : ℂ)) * (r : ℂ) ^ (μ - 1 / 4) := by
    rw [Complex.Gamma_eq_integral ha]
    unfold Complex.GammaIntegral
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    simp [Complex.ofReal_exp, hexp]
  rw [hG]
  unfold wJ2
  refine tendsto_integral_filter_of_dominated_convergence
    (fun r => ‖Complex.exp (-(r : ℂ)) * (r : ℂ) ^ (μ - 1 / 4)‖) ?_ ?_ ?_ ?_
  · refine Filter.Eventually.of_forall fun t => ?_
    exact (by fun_prop : Measurable fun r : ℝ => Complex.exp (-(r : ℂ)) * (r : ℂ) ^ (μ - 1 / 4) *
      (1 + (r : ℂ) / (t : ℂ)) ^ (μ - 3 / 4)).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr : 0 < r := hr
    rw [norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    have : (1 + (r : ℂ) / (t : ℂ)) = ((1 + r / t : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    have h0 : 0 ≤ r / t := by positivity
    refine Real.rpow_le_one_of_one_le_of_nonpos (by linarith) ?_
    simp
    linarith
  · exact hint'.norm
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have h0 : Tendsto (fun t : ℝ => ((r / t : ℝ) : ℂ)) atTop (𝓝 0) := by
      have := (Complex.continuous_ofReal.tendsto 0).comp (Filter.Tendsto.div_atTop (tendsto_const_nhds (x := r)) (tendsto_id (α := ℝ)))
      rw [Complex.ofReal_zero] at this
      exact this
    have h1 : Tendsto (fun t : ℝ => (1 + ((r / t : ℝ) : ℂ))) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℂ))).add h0
    have h2 := ((continuousAt_cpow_const (b := μ - 3 / 4) (by simp)).tendsto).comp h1
    simp only [Complex.one_cpow] at h2
    have h3 := (tendsto_const_nhds (x := Complex.exp (-(r : ℂ)) * (r : ℂ) ^ (μ - 1 / 4))).mul h2
    simp only [mul_one] at h3
    refine h3.congr (fun t => ?_)
    simp [Complex.ofReal_div]

/-- `WhO` is positive for large `v` (`W_{κ,μ}(t) ~ t^κ e^{−t/2}`). -/
theorem WhO_pos (lam : ℝ) (hlam : 0 < lam) : ∃ V : ℝ, ∀ v : ℝ, V < v → 0 < WhO lam v := by
  obtain ⟨h0, h1, -⟩ := nu_facts lam hlam
  set μ := whitIndex lam with hμ
  have hμre : μ.re = (Complex.sqrt (1 / 4 - (lam : ℂ))).re / 2 := by simp [hμ, whitIndex]
  have ha : 0 < (μ + 3 / 4).re := by simp; rw [hμre]; linarith
  have hb : μ.re ≤ 3 / 4 := by rw [hμre]; linarith
  have hG : Complex.Gamma (μ + 3 / 4) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos ha
  have hT := tendsto_wJ2 μ ha hb
  have hT2 : Tendsto (fun v : ℝ => wJ2 μ (4 * Real.pi * v) / Complex.Gamma (μ + 3 / 4)) atTop (𝓝 1) := by
    have h4 : Tendsto (fun v : ℝ => 4 * Real.pi * v) atTop atTop :=
      tendsto_id.const_mul_atTop (by positivity)
    have := (hT.comp h4).div_const (Complex.Gamma (μ + 3 / 4))
    rwa [div_self hG] at this
  have hre : Tendsto (fun v : ℝ => (wJ2 μ (4 * Real.pi * v) / Complex.Gamma (μ + 3 / 4)).re) atTop (𝓝 1) := by
    have := (Complex.continuous_re.tendsto 1).comp hT2
    rw [Complex.one_re] at this
    exact this
  obtain ⟨V, hV⟩ := (eventually_atTop.1 ((hre.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1)))))
  refine ⟨max V 1, fun v hv => ?_⟩
  have hv1 : 1 < v := lt_of_le_of_lt (le_max_right _ _) hv
  have hv0 : 0 < v := by linarith
  have hVv := hV v (lt_of_le_of_lt (le_max_left _ _) hv).le
  have hvC : (v : ℂ) ≠ 0 := by exact_mod_cast hv0.ne'
  have ht : 0 < 4 * Real.pi * v := by positivity
  have hEq : (v : ℂ) ^ (1 / 4 : ℂ) * whittakerW (-(1 / 4)) μ (4 * Real.pi * v) =
      (((4 * Real.pi) ^ (-(1 / 4) : ℝ) * Real.exp (-2 * Real.pi * v) : ℝ) : ℂ) *
        (wJ2 μ (4 * Real.pi * v) / Complex.Gamma (μ + 3 / 4)) := by
    rw [whittakerW_mquarter_eq μ ht]
    have e1 : ((4 * Real.pi * v : ℝ) : ℂ) ^ (-(1 / 4) : ℂ) =
        (((4 * Real.pi) ^ (-(1 / 4) : ℝ) : ℝ) : ℂ) * (v : ℂ) ^ (-(1 / 4) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by positivity) hv0.le,
        Complex.ofReal_cpow (by positivity)]
      push_cast; rfl
    have e2 : Complex.exp (-((4 * Real.pi * v : ℝ) : ℂ) / 2) = ((Real.exp (-2 * Real.pi * v) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    have e3 : (v : ℂ) ^ (1 / 4 : ℂ) * (v : ℂ) ^ (-(1 / 4) : ℂ) = 1 := by
      rw [← Complex.cpow_add _ _ hvC]; simp
    rw [e1, e2]
    calc (v : ℂ) ^ (1 / 4 : ℂ) * ((((4 * Real.pi) ^ (-(1 / 4) : ℝ) : ℝ) : ℂ) * (v : ℂ) ^ (-(1 / 4) : ℂ) *
          ((Real.exp (-2 * Real.pi * v) : ℝ) : ℂ) * wJ2 μ (4 * Real.pi * v) / Complex.Gamma (μ + 3 / 4))
        = ((v : ℂ) ^ (1 / 4 : ℂ) * (v : ℂ) ^ (-(1 / 4) : ℂ)) * ((((4 * Real.pi) ^ (-(1 / 4) : ℝ) : ℝ) : ℂ) *
          ((Real.exp (-2 * Real.pi * v) : ℝ) : ℂ) * wJ2 μ (4 * Real.pi * v) / Complex.Gamma (μ + 3 / 4)) := by ring
      _ = _ := by rw [e3]; push_cast; ring
  unfold WhO WcO
  rw [hEq, Complex.re_ofReal_mul]
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)) (by linarith)

/-! ### ODE and decay (leaves) -/

/-- The weight `-1/2` Whittaker ODE operator `a ↦ −v² a'' + (4π²v² + πv) a + (v/2) a' − c a`. -/
def whOpO (c : ℂ) (a : ℝ → ℂ) (v : ℝ) : ℂ :=
  -(v : ℂ) ^ 2 * deriv (deriv a) v + (4 * Real.pi ^ 2 * (v : ℂ) ^ 2 + Real.pi * v) * a v +
    (v : ℂ) / 2 * deriv a v - c * a v

/-- The constant relating `WcO` and `whH`. -/
def whKO (μ : ℂ) : ℂ := (((4 * Real.pi : ℝ)) : ℂ) ^ (μ + 1 / 2) / Complex.Gamma (μ + 3 / 4)

lemma WcO_eq (μ : ℂ) {v : ℝ} (hv : 0 < v) :
    WcO μ v = whKO μ * whH (μ - 1 / 4) (μ - 1 / 4 - 1 / 2) (μ - 1 / 4 + 1) v := by
  have hv0 : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have hI : (∫ s in Ioi (0 : ℝ), Complex.exp (-((4 * Real.pi * v : ℝ) : ℂ) * s) * (s : ℂ) ^ (μ - -(1 / 4) - 1 / 2) *
      (1 + (s : ℂ)) ^ (μ + -(1 / 4) - 1 / 2)) =
      whM (μ - 1 / 4) (μ - 1 / 4 - 1 / 2) 0 (4 * Real.pi * v) := by
    unfold whM whG
    rw [show μ - -(1 / 4 : ℂ) - 1 / 2 = μ - 1 / 4 by ring,
      show μ + -(1 / 4 : ℂ) - 1 / 2 = μ - 1 / 4 - 1 / 2 by ring]
    simp only [pow_zero, mul_one, mul_assoc]
  unfold WcO whittakerW
  rw [hI]
  unfold whKO whH whU
  have e3 : (v : ℂ) ^ (1 / 4 : ℂ) * (v : ℂ) ^ (μ + 1 / 2) = (v : ℂ) ^ (μ - 1 / 4 + 1) := by
    rw [← Complex.cpow_add _ _ hv0]; congr 1; ring
  have e4 : Complex.exp (-((4 * Real.pi * v : ℝ) : ℂ) / 2) = Complex.exp (-(2 * (Real.pi : ℂ) * (v : ℂ))) := by
    congr 1; push_cast; ring
  rw [e4, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by positivity) hv.le,
    show μ - -(1 / 4 : ℂ) + 1 / 2 = μ + 3 / 4 by ring]
  push_cast
  linear_combination ((((4 : ℂ) * Real.pi) ^ (μ + 1 / 2) * Complex.exp (-(2 * (Real.pi : ℂ) * (v : ℂ))) /
    Complex.Gamma (μ + 3 / 4)) * whM (μ - 1 / 4) (μ - 1 / 4 - 1 / 2) 0 (4 * Real.pi * v)) * e3

lemma whHO_ode (p : ℂ) (hp : -1 < p.re) {v : ℝ} (hv : 0 < v) :
    whOpO (3 * (p + 1) / 2 - (p + 1) ^ 2) (whH p (p - 1 / 2) (p + 1)) v = 0 := by
  have hp1 : p + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this; linarith
  set q := p - 1 / 2 with hq
  set σ := p + 1 with hσ
  have hv0 : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have D1 : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (whH p q σ)
      (((σ / x - 2 * Real.pi) * whU σ x) * whM p q 0 (4 * Real.pi * x) +
        whU σ x * (-(4 * Real.pi : ℂ) * whM p q 1 (4 * Real.pi * x))) x := by
    intro x hx
    exact (hasDerivAt_whU σ hp1 hx).mul (hasDerivAt_whMc p q hp 0 hx)
  have D1' : ∀ x ∈ Ioi (0 : ℝ), deriv (whH p q σ) x =
      ((σ / x - 2 * Real.pi) * whU σ x) * whM p q 0 (4 * Real.pi * x) +
        whU σ x * (-(4 * Real.pi : ℂ) * whM p q 1 (4 * Real.pi * x)) := fun x hx => (D1 x hx).deriv
  have D2 : HasDerivAt (fun x : ℝ => ((σ / x - 2 * Real.pi) * whU σ x) * whM p q 0 (4 * Real.pi * x) +
        whU σ x * (-(4 * Real.pi : ℂ) * whM p q 1 (4 * Real.pi * x)))
      (((-σ / (v : ℂ) ^ 2 + (σ / v - 2 * Real.pi) ^ 2) * whU σ v) * whM p q 0 (4 * Real.pi * v) +
        ((σ / v - 2 * Real.pi) * whU σ v) * (-(4 * Real.pi : ℂ) * whM p q 1 (4 * Real.pi * v)) +
        (((σ / v - 2 * Real.pi) * whU σ v) * (-(4 * Real.pi : ℂ) * whM p q 1 (4 * Real.pi * v)) +
          whU σ v * (-(4 * Real.pi : ℂ) * (-(4 * Real.pi : ℂ) * whM p q 2 (4 * Real.pi * v))))) v := by
    refine (((hasDerivAt_whU1 σ hp1 hv).mul (hasDerivAt_whMc p q hp 0 hv)).add
      ((hasDerivAt_whU σ hp1 hv).mul ((hasDerivAt_whMc p q hp 1 hv).const_mul (-(4 * Real.pi : ℂ))))).congr_deriv ?_
    ring
  have hd2 := ((Filter.eventuallyEq_of_mem (Ioi_mem_nhds hv) D1').deriv_eq).trans D2.deriv
  have E := moment_rel p q hp (t := 4 * Real.pi * v) (by positivity)
  unfold whOpO
  rw [hd2, D1' v hv]
  simp only [whH]
  push_cast at E
  have hq' : p + q + 2 = 2 * σ - 1 / 2 := by rw [hq, hσ]; ring
  have E' : -(4 * (Real.pi : ℂ) * v) * whM p q 2 (4 * Real.pi * v) +
      (-(4 * (Real.pi : ℂ) * v) + (2 * σ - 1 / 2)) * whM p q 1 (4 * Real.pi * v) +
      σ * whM p q 0 (4 * Real.pi * v) = 0 := by
    rw [hσ]; linear_combination E - whM p q 1 (4 * Real.pi * v) * hq'
  field_simp
  linear_combination (8 * (Real.pi : ℂ) * v * whU σ v) * E'

lemma whOpO_eq_real (c : ℝ) (F : ℝ → ℂ) (v : ℝ) :
    whOpO (c : ℂ) F v = ((-v ^ 2 : ℝ) : ℂ) * deriv (deriv F) v + ((4 * Real.pi ^ 2 * v ^ 2 + Real.pi * v : ℝ) : ℂ) * F v +
      ((v / 2 : ℝ) : ℂ) * deriv F v - (c : ℂ) * F v := by
  unfold whOpO; push_cast; ring

lemma whOpO_re (c : ℝ) {F : ℝ → ℂ} (hF : ContDiffOn ℝ 2 F (Ioi 0)) {v : ℝ} (hv : 0 < v)
    (h : whOpO (c : ℂ) F v = 0) : whOpO (c : ℂ) (fun v => ((F v).re : ℂ)) v = 0 := by
  set L : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM with hL
  have hLz : ∀ z, L z = ((z.re : ℝ) : ℂ) := fun z => rfl
  have hF' : (2 : WithTop ℕ∞) = 1 + 1 := by norm_num
  rw [hF', contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi] at hF
  obtain ⟨hdiff, -, hd⟩ := hF
  have hdd : DifferentiableOn ℝ (deriv F) (Ioi 0) := hd.differentiableOn (by norm_num)
  have hFd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun v => ((F v).re : ℂ)) (L (deriv F x)) x := fun x hx =>
    L.hasFDerivAt.comp_hasDerivAt x
      ((hdiff x hx).differentiableAt (isOpen_Ioi.mem_nhds hx)).hasDerivAt
  have hderiv1 : deriv (fun v => ((F v).re : ℂ)) =ᶠ[𝓝 v] fun x => L (deriv F x) := by
    filter_upwards [Ioi_mem_nhds hv] with x hx using (hFd x hx).deriv
  have hderiv2 : deriv (deriv (fun v => ((F v).re : ℂ))) v = L (deriv (deriv F) v) := by
    rw [hderiv1.deriv_eq]
    exact (L.hasFDerivAt.comp_hasDerivAt v
      ((hdd v hv).differentiableAt (isOpen_Ioi.mem_nhds hv)).hasDerivAt).deriv
  rw [whOpO_eq_real] at h
  have hz' : (-v ^ 2) * (deriv (deriv F) v).re + (4 * Real.pi ^ 2 * v ^ 2 + Real.pi * v) * (F v).re +
      (v / 2) * (deriv F v).re - c * (F v).re = 0 := by
    have := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, Complex.zero_re] at this
    linarith
  rw [whOpO_eq_real, hderiv2, (hFd v hv).deriv]
  simp only [hLz]
  exact_mod_cast hz'

lemma whOpO_smul (c K : ℂ) {F : ℝ → ℂ} (hF : ContDiffOn ℝ 2 F (Ioi 0)) {v : ℝ} (hv : 0 < v) :
    whOpO c (fun v => K * F v) v = K * whOpO c F v := by
  have hF' : (2 : WithTop ℕ∞) = 1 + 1 := by norm_num
  rw [hF', contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi] at hF
  obtain ⟨hdiff, -, hd⟩ := hF
  have hdd : DifferentiableOn ℝ (deriv F) (Ioi 0) := hd.differentiableOn (by norm_num)
  have h1 : ∀ x ∈ Ioi (0 : ℝ), deriv (fun v => K * F v) x = K * deriv F x := fun x hx =>
    (((hdiff x hx).differentiableAt (isOpen_Ioi.mem_nhds hx)).hasDerivAt.const_mul K).deriv
  have h2 : deriv (deriv fun v => K * F v) v = K * deriv (deriv F) v := by
    rw [(Filter.eventuallyEq_of_mem (Ioi_mem_nhds hv) h1).deriv_eq]
    exact (((hdd v hv).differentiableAt (isOpen_Ioi.mem_nhds hv)).hasDerivAt.const_mul K).deriv
  unfold whOpO
  rw [h1 v hv, h2]
  ring

lemma whOpO_congr (c : ℂ) {F G : ℝ → ℂ} {v : ℝ} (hv : 0 < v) (h : ∀ x ∈ Ioi (0 : ℝ), F x = G x) :
    whOpO c F v = whOpO c G v := by
  have e : F =ᶠ[𝓝 v] G := Filter.eventuallyEq_of_mem (Ioi_mem_nhds hv) h
  unfold whOpO
  rw [e.deriv_eq, e.deriv.deriv_eq, e.self_of_nhds]

lemma whitIndexO_facts (lam : ℝ) :
    0 ≤ (whitIndex lam).re ∧ 3 * ((whitIndex lam) - 1 / 4 + 1) / 2 - ((whitIndex lam) - 1 / 4 + 1) ^ 2
      = (lam : ℂ) / 4 + 1 / 2 := by
  have hs := sqrt_sq' (1 / 4 - (lam : ℂ))
  refine ⟨?_, ?_⟩
  · unfold whitIndex
    rw [Complex.div_ofNat_re]
    exact div_nonneg (re_sqrt_nonneg _) (by norm_num)
  · unfold whitIndex
    linear_combination (-1 / 4 : ℂ) * hs

/-- **`WhO` is `C²` and solves the weight `-1/2` Whittaker ODE** `whOpO (λ/4 + 1/2) WhO = 0`
(`a = v^{-k/2} f(4πv)` with `k = -1/2` turns the ODE into Whittaker's equation with `κ = k/2 = -1/4`, and
`c = (k/2 - 1/2)² - μ² = 9/16 - μ² = λ/4 + 1/2`; same proof as `Wh_ode`). -/
theorem WhO_ode (lam : ℝ) :
    ContDiffOn ℝ 2 (fun v => (WhO lam v : ℂ)) (Ioi 0) ∧
      ∀ v : ℝ, 0 < v → whOpO ((lam : ℂ) / 4 + 1 / 2) (fun v => (WhO lam v : ℂ)) v = 0 := by
  obtain ⟨hre, hc⟩ := whitIndexO_facts lam
  set μ := whitIndex lam with hμ
  set p := μ - 1 / 4 with hpdef
  have hp : -1 < p.re := by
    simp only [hpdef, Complex.sub_re]; norm_num; linarith
  have hWh : ∀ v : ℝ, 0 < v → (WhO lam v : ℂ) = (((whKO μ * whH p (p - 1 / 2) (p + 1) v).re : ℝ) : ℂ) := by
    intro v hv
    unfold WhO
    rw [WcO_eq μ hv]
  have hsm : ContDiffOn ℝ 2 (fun v => whKO μ * whH p (p - 1 / 2) (p + 1) v) (Ioi 0) := by
    have := contDiffOn_const (c := whKO μ) |>.mul (contDiffOn_whH p (p - 1 / 2) (p + 1) hp 2)
    simpa using this
  refine ⟨?_, ?_⟩
  · exact (Complex.ofRealCLM.contDiff.comp_contDiffOn
      (Complex.reCLM.contDiff.comp_contDiffOn hsm)).congr (fun v hv => hWh v hv)
  · intro v hv
    have hcR : (lam : ℂ) / 4 + 1 / 2 = ((lam / 4 + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hcR, whOpO_congr _ hv (fun x hx => hWh x hx)]
    refine whOpO_re (lam / 4 + 1 / 2) hsm hv ?_
    have hH : ContDiffOn ℝ 2 (whH p (p - 1 / 2) (p + 1)) (Ioi 0) := by
      simpa using contDiffOn_whH p (p - 1 / 2) (p + 1) hp 2
    rw [← hcR, whOpO_smul _ _ hH hv, ← hc, whHO_ode p hp hv, mul_zero]

/-- **`WhO` and `WhO'` decay exponentially** (`W_{κ,μ}(t) ~ t^κ e^{−t/2}`, `t = 4πv`: rate `e^{−2πv}`). -/
theorem WhO_decay (lam : ℝ) : ∃ C : ℝ, ∀ v : ℝ, 1 ≤ v →
    ‖(WhO lam v : ℂ)‖ ≤ C * Real.exp (-Real.pi * v) ∧
      ‖deriv (fun v => (WhO lam v : ℂ)) v‖ ≤ C * Real.exp (-Real.pi * v) := by
  obtain ⟨hre, hc⟩ := whitIndexO_facts lam
  set μ := whitIndex lam with hμ
  set p := μ - 1 / 4 with hpdef
  have hp : -1 < p.re := by
    simp only [hpdef, Complex.sub_re]; norm_num; linarith
  have hσ : p + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this; linarith
  set σ := p + 1 with hσdef
  obtain ⟨B0, hB0⟩ := exists_norm_whM_le p (p - 1 / 2) hp 0 (by positivity : (0 : ℝ) < 4 * Real.pi)
  obtain ⟨B1, hB1⟩ := exists_norm_whM_le p (p - 1 / 2) hp 1 (by positivity : (0 : ℝ) < 4 * Real.pi)
  obtain ⟨Cp, hCp⟩ := poly_exp_bound σ.re
  have hWh : ∀ v : ℝ, 0 < v → (WhO lam v : ℂ) = (((whKO μ * whH p (p - 1 / 2) σ v).re : ℝ) : ℂ) := by
    intro v hv
    unfold WhO
    rw [WcO_eq μ hv]
  refine ⟨‖whKO μ‖ * (Cp * ((‖σ‖ + 2 * Real.pi) * B0 + 4 * Real.pi * B1 + B0)), fun v hv => ?_⟩
  have hv0 : 0 < v := by linarith
  have ht : 4 * Real.pi ≤ 4 * Real.pi * v := by nlinarith [Real.pi_pos]
  have hb0 := hB0 _ ht
  have hb1 := hB1 _ ht
  have hB0n : 0 ≤ B0 := (norm_nonneg _).trans hb0
  have hB1n : 0 ≤ B1 := (norm_nonneg _).trans hb1
  have hu := norm_whU σ hv0
  have hCpv := hCp v hv
  have hepos : 0 < Real.exp (-Real.pi * v) := Real.exp_pos _
  have hU0 : 0 ≤ ‖whU σ v‖ := norm_nonneg _
  have hUle : ‖whU σ v‖ ≤ Cp * Real.exp (-Real.pi * v) := by
    rw [hu]; rw [neg_mul]; exact hCpv
  have hCpn : 0 ≤ Cp * Real.exp (-Real.pi * v) := hU0.trans hUle
  have hK0 : 0 ≤ ‖whKO μ‖ := norm_nonneg _
  have hL : ∀ z : ℂ, ‖((z.re : ℝ) : ℂ)‖ ≤ ‖z‖ := fun z => by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact Complex.abs_re_le_norm z
  have hsig : ‖(σ / v - 2 * Real.pi : ℂ)‖ ≤ ‖σ‖ + 2 * Real.pi := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hv0.le, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    simp only [Complex.norm_ofNat]
    have : ‖σ‖ / v ≤ ‖σ‖ := div_le_self (norm_nonneg _) hv
    linarith
  constructor
  · rw [hWh v hv0]
    refine (hL _).trans ?_
    rw [norm_mul]
    unfold whH
    rw [norm_mul]
    calc ‖whKO μ‖ * (‖whU σ v‖ * ‖whM p (p - 1 / 2) 0 (4 * Real.pi * v)‖)
        ≤ ‖whKO μ‖ * ((Cp * Real.exp (-Real.pi * v)) * B0) := by gcongr
      _ ≤ _ := by
        have : 0 ≤ (‖σ‖ + 2 * Real.pi) * B0 + 4 * Real.pi * B1 := by positivity
        nlinarith [mul_nonneg hK0 (mul_nonneg hCpn hB0n), mul_nonneg hK0 (mul_nonneg hCpn this)]
  · have hev : (fun v => (WhO lam v : ℂ)) =ᶠ[𝓝 v]
        fun x => ((Complex.reCLM (whKO μ * whH p (p - 1 / 2) σ x) : ℝ) : ℂ) := by
      filter_upwards [Ioi_mem_nhds hv0] with x hx using hWh x hx
    have hD : HasDerivAt (fun x => (((Complex.reCLM (whKO μ * whH p (p - 1 / 2) σ x)) : ℝ) : ℂ))
        ((((whKO μ * (((σ / v - 2 * Real.pi) * whU σ v) * whM p (p - 1 / 2) 0 (4 * Real.pi * v) +
        whU σ v * (-(4 * Real.pi : ℂ) * whM p (p - 1 / 2) 1 (4 * Real.pi * v)))).re : ℝ)) : ℂ) v := by
      have := (Complex.ofRealCLM.comp Complex.reCLM).hasFDerivAt.comp_hasDerivAt v
        ((hasDerivAt_whH p (p - 1 / 2) σ hp hσ hv0).const_mul (whKO μ))
      exact this
    rw [hev.deriv_eq, hD.deriv]
    refine (hL _).trans ?_
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hK0).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_mul]
    have h4 : ‖(-(4 * Real.pi : ℂ))‖ = 4 * Real.pi := by
      rw [norm_neg, norm_mul, Complex.norm_real]; simp [Real.pi_pos.le]
    rw [h4]
    have h1 : ‖(σ / v - 2 * Real.pi : ℂ)‖ * ‖whU σ v‖ * ‖whM p (p - 1 / 2) 0 (4 * Real.pi * v)‖ ≤
        (‖σ‖ + 2 * Real.pi) * (Cp * Real.exp (-Real.pi * v)) * B0 := by gcongr
    have h2 : ‖whU σ v‖ * (4 * Real.pi * ‖whM p (p - 1 / 2) 1 (4 * Real.pi * v)‖) ≤
        (Cp * Real.exp (-Real.pi * v)) * (4 * Real.pi * B1) := by gcongr
    have h3 : 0 ≤ ‖whKO μ‖ * (Cp * Real.exp (-Real.pi * v)) * B0 :=
      mul_nonneg (mul_nonneg hK0 hCpn) hB0n
    calc ‖whKO μ‖ * (‖(σ / v - 2 * Real.pi : ℂ)‖ * ‖whU σ v‖ * ‖whM p (p - 1 / 2) 0 (4 * Real.pi * v)‖ +
          ‖whU σ v‖ * (4 * Real.pi * ‖whM p (p - 1 / 2) 1 (4 * Real.pi * v)‖))
        ≤ ‖whKO μ‖ * ((‖σ‖ + 2 * Real.pi) * (Cp * Real.exp (-Real.pi * v)) * B0 +
          (Cp * Real.exp (-Real.pi * v)) * (4 * Real.pi * B1)) := by gcongr
      _ ≤ _ := by nlinarith

/-! ### Mellin transform -/

lemma measurable_WcO (μ : ℂ) : Measurable (WcO μ) := by
  unfold WcO
  have := measurable_whittakerW (-(1 / 4)) μ
  fun_prop

/-- `e^{-t/2} W_{-1/4,μ}(t)`. -/
def MfO (μ : ℂ) (t : ℝ) : ℂ := Complex.exp (-(t : ℂ) / 2) * whittakerW (-(1 / 4)) μ t

/-- Integrand in `(v, y)` of the Mellin transform of `y ↦ y² ∫ shimWeightOdd(y,v) WcO(v) dv`. -/
def PhiKO (s μ : ℂ) (p : ℝ × ℝ) : ℂ :=
  (p.2 : ℂ) ^ (s - 1) * ((p.2 : ℂ) ^ 2 * (shimWeightOdd p.2 p.1 : ℂ) * WcO μ p.1)

lemma PhiKO_eq (s μ : ℂ) {v y : ℝ} (hy : 0 < y) :
    PhiKO s μ (v, y) = ((shimAO v : ℂ) * WcO μ v) *
      ((y : ℂ) ^ (s + 1 + 1 - 1) * Complex.exp (-((Real.pi / (4 * v) * y ^ 2 : ℝ) : ℂ))) := by
  have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have : (y : ℂ) ^ (s + 1 + 1 - 1) = (y : ℂ) ^ (s - 1) * (y : ℂ) ^ 2 := by
    rw [show s + 1 + 1 - 1 = (s - 1) + (2 : ℕ) by push_cast; ring, Complex.cpow_add _ _ hyC,
      Complex.cpow_natCast]
  rw [this]
  unfold PhiKO
  simp only [shimWeightOdd_eq]
  push_cast
  ring

lemma shimAO_WcO_identity (s μ : ℂ) {v : ℝ} (hv : 0 < v) :
    ((shimAO v : ℂ) * WcO μ v) * ((1 / 2 : ℂ) * ((4 * v / Real.pi : ℝ) : ℂ) ^ ((s + 1 + 1) / 2) *
        Complex.Gamma ((s + 1 + 1) / 2)) =
      (1 / 2 : ℂ) * Complex.Gamma ((s + 1 + 1) / 2) * ((4 / Real.pi : ℝ) : ℂ) ^ ((s + 1 + 1) / 2) *
        ((v : ℂ) ^ (s / 2 - 1 / 4 - 1) * MfO μ (4 * Real.pi * v)) := by
  have hvC : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have hsq : ((Real.sqrt v : ℝ) : ℂ) = (v : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hv.le]; push_cast; rfl
  have h4 : ((4 * v / Real.pi : ℝ) : ℂ) ^ ((s + 1 + 1) / 2) =
      ((4 / Real.pi : ℝ) : ℂ) ^ ((s + 1 + 1) / 2) * (v : ℂ) ^ ((s + 1 + 1) / 2) := by
    rw [show 4 * v / Real.pi = 4 / Real.pi * v by ring, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (by positivity) hv.le]
  have hv2 : (v : ℂ) ^ 2 = (v : ℂ) ^ (2 : ℂ) := by rw [Complex.cpow_ofNat]
  have hkey : ((v : ℂ) ^ (2 : ℂ))⁻¹ * ((v : ℂ) ^ (1 / 2 : ℂ))⁻¹ * (v : ℂ) ^ ((s + 1 + 1) / 2) *
      (v : ℂ) ^ (1 / 4 : ℂ) = (v : ℂ) ^ (s / 2 - 1 / 4 - 1) := by
    rw [← Complex.cpow_neg, ← Complex.cpow_neg, ← Complex.cpow_add _ _ hvC, ← Complex.cpow_add _ _ hvC,
      ← Complex.cpow_add _ _ hvC]
    congr 1; ring
  have hex : Complex.exp (-2 * (Real.pi : ℂ) * (v : ℂ)) = Complex.exp (-(4 * (Real.pi : ℂ) * (v : ℂ)) / 2) := by
    congr 1; ring
  rw [h4]
  unfold shimAO WcO MfO
  push_cast
  rw [hsq, ← hkey, hv2, hex]
  ring

lemma measurable_PhiKO (s μ : ℂ) : Measurable (PhiKO s μ) := by
  have := measurable_WcO μ
  unfold PhiKO shimWeightOdd
  fun_prop

/-- Integrability of `v ↦ v^{ϖ-1} MfO(4πv)` for real `ϖ = σ/2 - 1/4`. -/
lemma integrableOn_vMfO (μ : ℂ) (σ : ℝ) (hμ0 : 0 ≤ μ.re) (hμ1 : μ.re ≤ 1 / 4) (hσ : 1 / 2 < σ) :
    IntegrableOn (fun v : ℝ => (v : ℂ) ^ ((σ : ℂ) / 2 - 1 / 4 - 1) * MfO μ (4 * Real.pi * v)) (Ioi 0) := by
  have h := (whittakerW_mellin (-(1 / 4)) μ ((σ : ℂ) / 2 - 1 / 4) (by simp; linarith) (by simp; linarith)
    (by simp; linarith)).1
  have h2 : MellinConvergent (MfO μ) ((σ : ℂ) / 2 - 1 / 4) := by
    simpa only [MellinConvergent, smul_eq_mul, MfO] using h
  have h3 := (MellinConvergent.comp_mul_left (f := MfO μ) (s := (σ : ℂ) / 2 - 1 / 4)
    (a := 4 * Real.pi) (by positivity)).2 h2
  simpa only [MellinConvergent, smul_eq_mul] using h3

lemma integral_norm_PhiKO_y (s μ : ℂ) (hs : 0 < s.re + 1) {v : ℝ} (hv : 0 < v) :
    ∫ y in Ioi (0 : ℝ), ‖PhiKO s μ (v, y)‖ =
      ‖(1 / 2 : ℂ) * Complex.Gamma (((s.re + 1 : ℝ) + 1) / 2) * ((4 / Real.pi : ℝ) : ℂ) ^ (((s.re : ℂ) + 1 + 1) / 2) *
        ((v : ℂ) ^ ((s.re : ℂ) / 2 - 1 / 4 - 1) * MfO μ (4 * Real.pi * v))‖ := by
  have hc : 0 < Real.pi / (4 * v) := by positivity
  have e : ∀ y ∈ Ioi (0 : ℝ), ‖PhiKO s μ (v, y)‖ = ‖(shimAO v : ℂ) * WcO μ v‖ *
      ‖(y : ℂ) ^ (((s.re + 1 : ℝ) : ℂ) + 1 - 1) * Complex.exp (-((Real.pi / (4 * v) * y ^ 2 : ℝ) : ℂ))‖ := by
    intro y hy
    have hy : 0 < y := hy
    have hn : ‖(y : ℂ) ^ (s + 1 + 1 - 1) * Complex.exp (-((Real.pi / (4 * v) * y ^ 2 : ℝ) : ℂ))‖ =
        ‖(y : ℂ) ^ (((s.re + 1 : ℝ) : ℂ) + 1 - 1) * Complex.exp (-((Real.pi / (4 * v) * y ^ 2 : ℝ) : ℂ))‖ := by
      simp only [norm_mul]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy, Complex.norm_cpow_eq_rpow_re_of_pos hy]
      simp
    rw [PhiKO_eq s μ hy, norm_mul, hn]
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
    gauss_norm_eq hc (σ := s.re + 1) (by linarith)]
  rw [← norm_mul]
  have := shimAO_WcO_identity (s.re : ℂ) μ hv
  have h1 : (1 / (Real.pi / (4 * v)) : ℝ) = 4 * v / Real.pi := by field_simp
  rw [h1]
  have hG : (((s.re + 1 : ℝ) : ℂ) + 1) / 2 = ((s.re : ℂ) + 1 + 1) / 2 := by push_cast; ring
  rw [hG, this]

theorem integrable_PhiKO (s μ : ℂ) (hμ0 : 0 ≤ μ.re) (hμ1 : μ.re ≤ 1 / 4) (hs : 1 / 2 < s.re) :
    Integrable (PhiKO s μ) ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  rw [integrable_prod_iff (measurable_PhiKO s μ).aestronglyMeasurable]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv : 0 < v := hv
    have hc : 0 < Real.pi / (4 * v) := by positivity
    have h := (gauss_integrable hc (s := s + 1 + 1) (by simp; linarith)).const_mul
      ((shimAO v : ℂ) * WcO μ v)
    refine h.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact (PhiKO_eq s μ hy).symm
  · have h := ((integrableOn_vMfO μ s.re hμ0 hμ1 hs).const_mul
      ((1 / 2 : ℂ) * Complex.Gamma (((s.re + 1 : ℝ) + 1) / 2) *
        ((4 / Real.pi : ℝ) : ℂ) ^ (((s.re : ℂ) + 1 + 1) / 2))).norm
    refine IntegrableOn.congr_fun h (fun v hv => ?_) measurableSet_Ioi
    have hv : 0 < v := hv
    exact (integral_norm_PhiKO_y s μ (by linarith) hv).symm

/-- `y ↦ y² ∫₀^∞ shimWeightOdd(y,v) WcO(v) dv`. -/
def F2 (μ : ℂ) (y : ℝ) : ℂ := (y : ℂ) ^ 2 * ∫ v in Ioi (0 : ℝ), (shimWeightOdd y v : ℂ) * WcO μ v

/-- **Mellin transform of the odd unfolded Shimura integral.** -/
theorem mellin_F2 (s μ : ℂ) (hμ0 : 0 ≤ μ.re) (hμ1 : μ.re ≤ 1 / 4) (hs : 1 / 2 < s.re) :
    MellinConvergent (F2 μ) s ∧
      mellin (F2 μ) s = (1 / 2 : ℂ) * ((4 / Real.pi : ℝ) : ℂ) ^ ((s + 1 + 1) / 2) *
        ((4 * Real.pi : ℝ) : ℂ) ^ (-(s / 2 - 1 / 4)) *
        (Complex.Gamma (s / 2 - 1 / 4 + μ + 1 / 2) * Complex.Gamma (s / 2 - 1 / 4 - μ + 1 / 2)) := by
  have hint := integrable_PhiKO s μ hμ0 hμ1 hs
  have hsw := hint.swap
  have hrow : ∀ y ∈ Ioi (0 : ℝ), (y : ℂ) ^ (s - 1) • F2 μ y = ∫ v in Ioi (0 : ℝ), PhiKO s μ (v, y) := by
    intro y hy
    unfold F2 PhiKO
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
    rw [integral_integral_swap (f := fun y v => PhiKO s μ (v, y)) hsw]
    have hy : ∀ v ∈ Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ), PhiKO s μ (v, y) =
        ((1 / 2 : ℂ) * Complex.Gamma ((s + 1 + 1) / 2) * ((4 / Real.pi : ℝ) : ℂ) ^ ((s + 1 + 1) / 2)) *
          ((v : ℂ) ^ (s / 2 - 1 / 4 - 1) * MfO μ (4 * Real.pi * v)) := by
      intro v hv
      have hv : 0 < v := hv
      have hc : 0 < Real.pi / (4 * v) := by positivity
      have e : ∀ y ∈ Ioi (0 : ℝ), PhiKO s μ (v, y) = ((shimAO v : ℂ) * WcO μ v) *
          ((y : ℂ) ^ (s + 1 + 1 - 1) * Complex.exp (-((Real.pi / (4 * v) * y ^ 2 : ℝ) : ℂ))) :=
        fun y hy => PhiKO_eq s μ hy
      rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
        gauss_mellin hc (s := s + 1 + 1) (by simp; linarith)]
      have h1 : (1 / (Real.pi / (4 * v)) : ℝ) = 4 * v / Real.pi := by field_simp
      rw [h1, shimAO_WcO_identity s μ hv]
    rw [setIntegral_congr_fun measurableSet_Ioi hy, integral_const_mul]
    have hm := mellin_comp_mul_left (MfO μ) (s / 2 - 1 / 4) (a := 4 * Real.pi) (by positivity)
    unfold mellin at hm
    simp only [smul_eq_mul] at hm
    rw [hm]
    have hM := (whittakerW_mellin (-(1 / 4)) μ (s / 2 - 1 / 4) (by simp; linarith) (by simp; linarith)
      (by simp; linarith)).2
    have hM' : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s / 2 - 1 / 4 - 1) * MfO μ t =
        Complex.Gamma (s / 2 - 1 / 4 + μ + 1 / 2) * Complex.Gamma (s / 2 - 1 / 4 - μ + 1 / 2) /
          Complex.Gamma (s / 2 - 1 / 4 + 1 - -(1 / 4)) := hM
    rw [hM']
    have hG : Complex.Gamma ((s + 1 + 1) / 2) = Complex.Gamma (s / 2 - 1 / 4 + 1 - -(1 / 4)) := by
      congr 1; ring
    have hne : Complex.Gamma (s / 2 - 1 / 4 + 1 - -(1 / 4)) ≠ 0 := by
      rw [← hG]; exact Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
    rw [hG]
    generalize Complex.Gamma (s / 2 - 1 / 4 + 1 - -(1 / 4)) = D at hne ⊢
    generalize Complex.Gamma (s / 2 - 1 / 4 + μ + 1 / 2) = B
    generalize Complex.Gamma (s / 2 - 1 / 4 - μ + 1 / 2) = C
    field_simp

/-- The constant `κ₀' = 2^{7/2} π^{-1/4}`. -/
def kappaO : ℝ := Real.exp (9 / 2 * Real.log 2 - 1 / 4 * Real.log Real.pi) / 2

lemma kappaO_pos : 0 < kappaO := by unfold kappaO; positivity

lemma const_ratioO (s : ℂ) :
    (1 / 2 : ℂ) * ((4 / Real.pi : ℝ) : ℂ) ^ ((s + 1 + 1) / 2) * ((4 * Real.pi : ℝ) : ℂ) ^ (-(s / 2 - 1 / 4)) =
      (kappaO : ℂ) * ((2 : ℂ) ^ (s + 1 / 2 - 2) * ((2 * Real.pi : ℝ) : ℂ) ^ (-(s + 1 / 2))) := by
  have hπ : 0 < Real.pi := Real.pi_pos
  have l4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h1 : ((4 / Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (4 / Real.pi : ℝ) ≠ 0)
  have h2 : ((4 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (4 * Real.pi : ℝ) ≠ 0)
  have h3 : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  have h4 : (2 : ℂ) ≠ 0 := by norm_num
  have key : ((4 / Real.pi : ℝ) : ℂ) ^ ((s + 1 + 1) / 2) * ((4 * Real.pi : ℝ) : ℂ) ^ (-(s / 2 - 1 / 4)) =
      ((Real.exp (9 / 2 * Real.log 2 - 1 / 4 * Real.log Real.pi) : ℝ) : ℂ) *
        ((2 : ℂ) ^ (s + 1 / 2 - 2) * ((2 * Real.pi : ℝ) : ℂ) ^ (-(s + 1 / 2))) := by
    rw [Complex.cpow_def_of_ne_zero h1, Complex.cpow_def_of_ne_zero h2, Complex.cpow_def_of_ne_zero h3,
      Complex.cpow_def_of_ne_zero h4, Complex.ofReal_exp]
    simp only [← Complex.exp_add]
    congr 1
    rw [← Complex.ofReal_log (by positivity), ← Complex.ofReal_log (by positivity),
      ← Complex.ofReal_log (by positivity), show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_log (by norm_num)]
    rw [Real.log_div (by norm_num) hπ.ne', Real.log_mul (by norm_num) hπ.ne',
      Real.log_mul (by norm_num) hπ.ne', l4]
    push_cast
    ring
  rw [mul_assoc, key, kappaO]
  push_cast
  ring

lemma measurable_sliceO (μ : ℂ) (y : ℝ) : Measurable (fun v : ℝ => (shimWeightOdd y v : ℂ) * WcO μ v) := by
  have := measurable_WcO μ
  unfold shimWeightOdd
  fun_prop

/-- For each `y₀ > 0` there is `y₁ ∈ (0, y₀)` with integrable slice. -/
lemma exists_good_sliceO (μ : ℂ) (hμ0 : 0 ≤ μ.re) (hμ1 : μ.re ≤ 1 / 4) {y₀ : ℝ} (hy₀ : 0 < y₀) :
    ∃ y₁ ∈ Ioo 0 y₀, Integrable (fun v : ℝ => (shimWeightOdd y₁ v : ℂ) * WcO μ v) (volume.restrict (Ioi 0)) := by
  have hint := integrable_PhiKO 1 μ hμ0 hμ1 (by norm_num)
  have hae := hint.prod_left_ae
  have hae2 : ∀ᵐ y ∂(volume.restrict (Ioo 0 y₀)), Integrable (fun v => PhiKO 1 μ (v, y))
      (volume.restrict (Ioi (0 : ℝ))) :=
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hae
  haveI : (ae (volume.restrict (Ioo 0 y₀))).NeBot := ae_restrict_neBot.2 (by simp [hy₀])
  have hmem : ∀ᵐ y ∂(volume.restrict (Ioo 0 y₀)), y ∈ Ioo 0 y₀ := ae_restrict_mem measurableSet_Ioo
  obtain ⟨y₁, h1, h2⟩ := (hae2.and hmem).exists
  refine ⟨y₁, h2, ?_⟩
  have hy1 : 0 < y₁ := h2.1
  have := h1.const_mul ((y₁ : ℂ) ^ ((1 : ℂ) - 1) * (y₁ : ℂ) ^ 2)⁻¹
  refine this.congr (Filter.Eventually.of_forall fun v => ?_)
  simp only [PhiKO]
  have hyC : (y₁ : ℂ) ≠ 0 := by exact_mod_cast hy1.ne'
  simp only [sub_self, Complex.cpow_zero, one_mul]
  field_simp

/-- Slices are integrable for every `y > 0`. -/
lemma slice_integrableO (μ : ℂ) (hμ0 : 0 ≤ μ.re) (hμ1 : μ.re ≤ 1 / 4) {y : ℝ} (hy : 0 < y) :
    Integrable (fun v : ℝ => (shimWeightOdd y v : ℂ) * WcO μ v) (volume.restrict (Ioi 0)) := by
  obtain ⟨y₁, hy₁, hI⟩ := exists_good_sliceO μ hμ0 hμ1 hy
  refine hI.norm.mono' (measurable_sliceO μ y).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  have hv : 0 < v := hv
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (shimWeightOdd_nonneg hv),
    Real.norm_of_nonneg (shimWeightOdd_nonneg hv)]
  exact mul_le_mul_of_nonneg_right (shimWeightOdd_anti hv hy₁.1.le hy₁.2.le) (norm_nonneg _)

lemma continuousAt_F2 (μ : ℂ) (hμ0 : 0 ≤ μ.re) (hμ1 : μ.re ≤ 1 / 4) {y₀ : ℝ} (hy₀ : 0 < y₀) :
    ContinuousAt (F2 μ) y₀ := by
  obtain ⟨y₁, hy₁, hI⟩ := exists_good_sliceO μ hμ0 hμ1 hy₀
  have hy1 : 0 < y₁ := hy₁.1
  have hcont : ContinuousOn (fun y : ℝ => ∫ v in Ioi (0 : ℝ), (shimWeightOdd y v : ℂ) * WcO μ v) (Ici y₁) := by
    refine continuousOn_of_dominated (bound := fun v => ‖(shimWeightOdd y₁ v : ℂ) * WcO μ v‖)
      (fun y _ => (measurable_sliceO μ y).aestronglyMeasurable) ?_ hI.norm ?_
    · intro y hy
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hv : 0 < v := hv
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (shimWeightOdd_nonneg hv), Real.norm_of_nonneg (shimWeightOdd_nonneg hv)]
      exact mul_le_mul_of_nonneg_right (shimWeightOdd_anti hv hy1.le hy) (norm_nonneg _)
    · refine Filter.Eventually.of_forall fun v => ?_
      refine Continuous.continuousOn ?_
      refine Continuous.mul (Complex.continuous_ofReal.comp ?_) continuous_const
      unfold shimWeightOdd
      fun_prop
  have : ContinuousOn (F2 μ) (Ici y₁) := by
    unfold F2
    exact ((Complex.continuous_ofReal.pow 2).continuousOn).mul hcont
  exact this.continuousAt (Ici_mem_nhds hy₁.2)

/-- Core identity: `F2 μ = κ₀' · √y K_ν(2πy)` for `ν = 2μ`, `0 ≤ Re μ ≤ 1/4`. -/
theorem F2_eq_profile (μ : ℂ) (hμ0 : 0 ≤ μ.re) (hμ1 : μ.re ≤ 1 / 4) {y : ℝ} (hy : 0 < y) :
    F2 μ y = (kappaO : ℂ) * OriginalPoincareBessel.profile (2 * μ) 1 y := by
  set P := OriginalPoincareBessel.profile (2 * μ) 1 with hP
  have hF : ∀ s : ℂ, s.re = 1 → MellinConvergent (F2 μ) s ∧ mellin (F2 μ) s =
      (1 / 2 : ℂ) * ((4 / Real.pi : ℝ) : ℂ) ^ ((s + 1 + 1) / 2) *
        ((4 * Real.pi : ℝ) : ℂ) ^ (-(s / 2 - 1 / 4)) *
        (Complex.Gamma (s / 2 - 1 / 4 + μ + 1 / 2) * Complex.Gamma (s / 2 - 1 / 4 - μ + 1 / 2)) :=
    fun s hs => mellin_F2 s μ hμ0 hμ1 (by rw [hs]; norm_num)
  have hPm : ∀ s : ℂ, s.re = 1 → MellinConvergent P s ∧ mellin P s =
      (2 : ℂ) ^ (s + 1 / 2 - 2) * ((2 * Real.pi : ℝ) : ℂ) ^ (-(s + 1 / 2)) *
          Complex.Gamma ((s + 1 / 2 + 2 * μ) / 2) * Complex.Gamma ((s + 1 / 2 - 2 * μ) / 2) := by
    intro s hs
    refine mellin_profile (2 * μ) s ?_
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    rw [hs, abs_of_nonneg (by linarith)]; linarith
  have key : ∀ s : ℂ, s.re = 1 → MellinConvergent (fun y => F2 μ y - (kappaO : ℂ) * P y) s ∧
      mellin (fun y => F2 μ y - (kappaO : ℂ) * P y) s = 0 := by
    intro s hs
    obtain ⟨hF1, hF2⟩ := hF s hs
    obtain ⟨hP1, hP2⟩ := hPm s hs
    have hP1' : MellinConvergent (fun y => (kappaO : ℂ) * P y) s := by
      simpa only [smul_eq_mul] using hP1.const_smul (kappaO : ℂ)
    refine ⟨?_, ?_⟩
    · simp only [MellinConvergent, smul_sub] at hF1 hP1' ⊢
      exact IntegrableOn.sub hF1 hP1'
    · have : mellin (fun y => F2 μ y - (kappaO : ℂ) * P y) s = mellin (F2 μ) s - (kappaO : ℂ) * mellin P s := by
        have hF1' : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) * F2 μ t) (Ioi 0) := by
          simpa [MellinConvergent] using hF1
        have hP1'' : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) * ((kappaO : ℂ) * P t)) (Ioi 0) := by
          simpa [MellinConvergent] using hP1'
        unfold mellin
        simp only [smul_eq_mul, mul_sub]
        rw [integral_sub hF1' hP1'', ← integral_const_mul]
        congr 2
        funext t
        ring
      rw [this, hF2, hP2, const_ratioO s]
      have e1 : s / 2 - 1 / 4 + μ + 1 / 2 = (s + 1 / 2 + 2 * μ) / 2 := by ring
      have e2 : s / 2 - 1 / 4 - μ + 1 / 2 = (s + 1 / 2 - 2 * μ) / 2 := by ring
      rw [e1, e2]; ring
  have hcont : ContinuousAt (fun y => F2 μ y - (kappaO : ℂ) * P y) y := by
    refine (continuousAt_F2 μ hμ0 hμ1 hy).sub (continuousAt_const.mul ?_)
    exact (OriginalPoincareBessel.continuousOn_profile (2 * μ) (n := 1) one_ne_zero).continuousAt
      (Ioi_mem_nhds hy)
  have := eq_zero_of_mellin_eq_zero 1 (fun y => F2 μ y - (kappaO : ℂ) * P y) hy
    (by simpa using (key 1 (by simp)).1) (fun t => (key _ (by simp)).2) hcont
  exact sub_eq_zero.1 this

/-- **O1b-Mellin.** `y² ∫₀^∞ shimWeightOdd(y,v) WhO(v) dv = κ₁ · √y K_ν(2πy)`, `κ₁ = 2^{7/2}π^{-1/4} > 0`. -/
theorem WhO_mellin (lam : ℝ) (hlam : 0 < lam) :
    ∃ κ₁ : ℝ, 0 < κ₁ ∧ ∀ y : ℝ, 0 < y →
      (y : ℂ) ^ 2 * ∫ v in Ioi (0 : ℝ), ((shimWeightOdd y v * WhO lam v : ℝ) : ℂ) =
        (κ₁ : ℂ) * OriginalPoincareBessel.profile (Complex.sqrt (1 / 4 - (lam : ℂ))) 1 y := by
  obtain ⟨h0, h1, -⟩ := nu_facts lam hlam
  set ν := Complex.sqrt (1 / 4 - (lam : ℂ)) with hν
  have hμ : whitIndex lam = ν / 2 := rfl
  have hμ0 : 0 ≤ (ν / 2).re := by simp; linarith
  have hμ1 : (ν / 2).re ≤ 1 / 4 := by simp; linarith
  refine ⟨kappaO, kappaO_pos, fun y hy => ?_⟩
  have hF := F2_eq_profile (ν / 2) hμ0 hμ1 hy
  rw [show 2 * (ν / 2) = ν by ring] at hF
  have hint := slice_integrableO (ν / 2) hμ0 hμ1 hy
  set I := ∫ v in Ioi (0 : ℝ), (shimWeightOdd y v : ℂ) * WcO (ν / 2) v with hI
  have hF1 : F2 (ν / 2) y = ((y ^ 2 : ℝ) : ℂ) * I := by
    unfold F2; rw [← hI]; push_cast; rfl
  have hIm : (F2 (ν / 2) y).im = 0 := by
    rw [hF, Complex.im_ofReal_mul, profile_im_eq_zero lam hlam y, mul_zero]
  have him : I.im = 0 := by
    rw [hF1, Complex.im_ofReal_mul] at hIm
    rcases mul_eq_zero.1 hIm with h | h
    · exfalso; have : 0 < y ^ 2 := by positivity
      linarith
    · exact h
  have hre : ∫ v in Ioi (0 : ℝ), shimWeightOdd y v * WhO lam v = I.re := by
    have h := integral_re hint
    simp only [RCLike.re_to_complex] at h
    rw [hI, ← h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    simp only
    rw [Complex.re_ofReal_mul]; rfl
  have hI' : I = ((I.re : ℝ) : ℂ) := Complex.ext (by simp) (by simpa using him)
  rw [integral_complex_ofReal, hre, ← hI', ← hF, hF1]
  push_cast; rfl

/-! ### Uniqueness of the decaying solution for the weight `-1/2` operator -/

section UniquenessO

/-- The ODE in solved form: `a'' = A a + B a'`. -/
theorem whOpO_solved {c : ℂ} {a : ℝ → ℂ} {v : ℝ} (hv : 0 < v) (h : whOpO c a v = 0) :
    deriv (deriv a) v = ((4 * Real.pi ^ 2 * (v : ℂ) ^ 2 + Real.pi * v - c) / (v : ℂ) ^ 2) * a v +
      (1 / (2 * (v : ℂ))) * deriv a v := by
  have hv0 : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  unfold whOpO at h
  apply mul_left_cancel₀ (pow_ne_zero 2 hv0)
  field_simp
  linear_combination (-2) * h

/-- The Wronskian `√v (a W' − a' W)` of two solutions is constant. -/
theorem wronskian_constO {c : ℂ} {a W : ℝ → ℂ} (ha : ContDiffOn ℝ 2 a (Ioi 0))
    (hW : ContDiffOn ℝ 2 W (Ioi 0)) (hao : ∀ v, 0 < v → whOpO c a v = 0)
    (hWo : ∀ v, 0 < v → whOpO c W v = 0) :
    ∀ v, 0 < v → ((Real.sqrt v : ℝ) : ℂ)⁻¹ * (a v * deriv W v - deriv a v * W v) =
      ((Real.sqrt 1 : ℝ) : ℂ)⁻¹ * (a 1 * deriv W 1 - deriv a 1 * W 1) := by
  set f : ℝ → ℂ := fun v => ((Real.sqrt v : ℝ) : ℂ)⁻¹ * (a v * deriv W v - deriv a v * W v) with hf
  have hder : ∀ v ∈ Ioi (0 : ℝ), HasDerivAt f 0 v := by
    intro v hv
    have hv : 0 < v := hv
    obtain ⟨ha1, ha2⟩ := contDiffOn_two_aux ha hv
    obtain ⟨hW1, hW2⟩ := contDiffOn_two_aux hW hv
    have hs : HasDerivAt (fun v : ℝ => ((Real.sqrt v : ℝ) : ℂ)) (((1 / (2 * Real.sqrt v) : ℝ)) : ℂ) v :=
      (Real.hasDerivAt_sqrt hv.ne').ofReal_comp
    have hw : HasDerivAt (fun v => a v * deriv W v - deriv a v * W v)
        (deriv a v * deriv W v + a v * deriv (deriv W) v -
          (deriv (deriv a) v * W v + deriv a v * deriv W v)) v :=
      (ha1.mul hW2).sub (ha2.mul hW1)
    have hsne : ((Real.sqrt v : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hv).ne'
    refine HasDerivAt.congr_deriv ((hs.inv hsne).mul hw) ?_
    have sa := whOpO_solved hv (hao v hv)
    have sW := whOpO_solved hv (hWo v hv)
    have hv0 : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
    have hsq : ((Real.sqrt v : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 hv).ne'
    have hsq2 : ((Real.sqrt v : ℝ) : ℂ) ^ 2 = (v : ℂ) := by
      exact_mod_cast Real.sq_sqrt hv.le
    rw [sa, sW]
    push_cast
    simp only [Pi.inv_apply]
    rw [← hsq2] at hv0 ⊢
    field_simp
    ring
  intro v hv
  exact isOpen_Ioi.is_const_of_deriv_eq_zero (f := f) (𝕜 := ℝ) isPreconnected_Ioi
    (fun v hv => (hder v hv).differentiableAt.differentiableWithinAt)
    (fun v hv => (hder v hv).deriv) hv (show (1 : ℝ) ∈ Ioi 0 by norm_num)

/-- The coefficient `A(t) = (4π²t² − πt − c)/t²` of the solved ODE. -/
def odeAO (c : ℂ) (t : ℝ) : ℂ := (4 * Real.pi ^ 2 * (t : ℂ) ^ 2 + Real.pi * t - c) / (t : ℂ) ^ 2

/-- The coefficient `B(t) = −1/(2t)` of the solved ODE. -/
def odeBO (t : ℝ) : ℂ := 1 / (2 * (t : ℂ))

/-- The vector field `(y₁, y₂) ↦ (y₂, A y₁ + B y₂)` of the first-order system. -/
def odeFieldO (c : ℂ) (t : ℝ) (y : ℂ × ℂ) : ℂ × ℂ := (y.2, odeAO c t * y.1 + odeBO t * y.2)

theorem odeFieldO_lipschitz (c : ℂ) {t : ℝ} {M : ℝ} (hA : ‖odeAO c t‖ ≤ M) (hB : ‖odeBO t‖ ≤ M) :
    LipschitzWith (1 + 2 * M).toNNReal (odeFieldO c t) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hA
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have hK : ((1 + 2 * M).toNNReal : ℝ) = 1 + 2 * M := Real.coe_toNNReal _ (by linarith)
  rw [hK, Prod.dist_eq (x := odeFieldO c t x), Prod.dist_eq (x := x)]
  simp only [odeFieldO]
  set D := max (dist x.1 y.1) (dist x.2 y.2) with hD
  have h1 : ‖x.1 - y.1‖ ≤ D := by rw [← dist_eq_norm]; exact le_max_left _ _
  have h2 : ‖x.2 - y.2‖ ≤ D := by rw [← dist_eq_norm]; exact le_max_right _ _
  have hD0 : 0 ≤ D := (norm_nonneg _).trans h1
  refine max_le (by rw [dist_eq_norm]; nlinarith) ?_
  rw [dist_eq_norm]
  calc ‖odeAO c t * x.1 + odeBO t * x.2 - (odeAO c t * y.1 + odeBO t * y.2)‖
      = ‖odeAO c t * (x.1 - y.1) + odeBO t * (x.2 - y.2)‖ := by congr 1; ring
    _ ≤ ‖odeAO c t‖ * ‖x.1 - y.1‖ + ‖odeBO t‖ * ‖x.2 - y.2‖ := by
        refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
    _ ≤ M * D + M * D := by
        gcongr
    _ ≤ _ := by nlinarith

/-- A solution of the Whittaker ODE (scaled by `k`) gives a solution of the first-order system. -/
theorem hasDerivAt_systemO {c : ℂ} {a : ℝ → ℂ} (ha : ContDiffOn ℝ 2 a (Ioi 0))
    (hao : ∀ v, 0 < v → whOpO c a v = 0) (k : ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => (k * a t, k * deriv a t)) (odeFieldO c t (k * a t, k * deriv a t)) t := by
  obtain ⟨h1, h2⟩ := contDiffOn_two_aux ha ht
  refine HasDerivAt.congr_deriv ((h1.const_mul k).prodMk (h2.const_mul k)) ?_
  have := whOpO_solved ht (hao t ht)
  simp only [odeFieldO, odeAO, odeBO, Prod.mk.injEq, true_and]
  rw [this]
  ring

/-- **Uniqueness of the decaying solution.**  If `a` and `W` solve the Whittaker ODE `whOpO c · = 0` on `(0,∞)`, `W`
does not vanish for large `v`, and the Wronskian `√v (a W' − a' W)` tends to `0` at `∞`, then `a = k W`. -/
theorem ode_uniqueO {c : ℂ} {a W : ℝ → ℂ} (ha : ContDiffOn ℝ 2 a (Ioi 0))
    (hW : ContDiffOn ℝ 2 W (Ioi 0)) (hao : ∀ v, 0 < v → whOpO c a v = 0)
    (hWo : ∀ v, 0 < v → whOpO c W v = 0) (hWne : ∃ V, ∀ v, V < v → W v ≠ 0)
    (hlim : Tendsto (fun v => ((Real.sqrt v : ℝ) : ℂ)⁻¹ * (a v * deriv W v - deriv a v * W v)
      ) atTop (𝓝 0)) : ∃ k : ℂ, ∀ v, 0 < v → a v = k * W v := by
  have hc := wronskian_constO ha hW hao hWo
  set C := ((Real.sqrt 1 : ℝ) : ℂ)⁻¹ * (a 1 * deriv W 1 - deriv a 1 * W 1)
  have hC : C = 0 := by
    refine tendsto_nhds_unique (f := fun v => ((Real.sqrt v : ℝ) : ℂ)⁻¹ * (a v * deriv W v - deriv a v * W v))
      (l := atTop) ?_ hlim
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with v hv using (hc v hv).symm
  have hw : ∀ v, 0 < v → a v * deriv W v - deriv a v * W v = 0 := by
    intro v hv
    have := hc v hv
    rw [hC] at this
    have hsq : ((Real.sqrt v : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hv).ne'
    exact (mul_eq_zero.1 this).resolve_left (inv_ne_zero hsq)
  obtain ⟨V, hV⟩ := hWne
  set v1 : ℝ := max V 0 + 1 with hv1
  have hv1pos : 0 < v1 := by have := le_max_right V 0; linarith
  have hv1V : V < v1 := by have := le_max_left V 0; linarith
  refine ⟨a v1 / W v1, fun v0 hv0 => ?_⟩
  have hW1 : W v1 ≠ 0 := hV v1 hv1V
  set k := a v1 / W v1 with hk
  set δ : ℝ := min v0 v1 / 2 with hδ
  set b : ℝ := max v0 v1 + 1 with hb
  have hδpos : 0 < δ := by have := lt_min hv0 hv1pos; linarith
  have hδ1 : δ < v1 := by have := min_le_right v0 v1; linarith
  have hδ0 : δ < v0 := by have := min_le_left v0 v1; linarith
  have h1b : v1 < b := by have := le_max_right v0 v1; linarith
  have h0b : v0 < b := by have := le_max_left v0 v1; linarith
  have hsub : Icc δ b ⊆ Ioi 0 := fun t ht => lt_of_lt_of_le hδpos ht.1
  -- bounds
  have hAc : ContinuousOn (odeAO c) (Icc δ b) := by
    unfold odeAO
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => ?_
    have : (t : ℂ) ≠ 0 := by exact_mod_cast (hsub ht).ne'
    exact pow_ne_zero 2 this
  have hBc : ContinuousOn odeBO (Icc δ b) := by
    unfold odeBO
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => ?_
    have : (t : ℂ) ≠ 0 := by exact_mod_cast (hsub ht).ne'
    simpa using this
  obtain ⟨MA, hMA⟩ := isCompact_Icc.exists_bound_of_continuousOn hAc
  obtain ⟨MB, hMB⟩ := isCompact_Icc.exists_bound_of_continuousOn hBc
  have hlip : ∀ t ∈ Ioo δ b, LipschitzOnWith (1 + 2 * max MA MB).toNNReal (odeFieldO c t) Set.univ :=
    fun t ht => (odeFieldO_lipschitz c ((hMA t (Ioo_subset_Icc_self ht)).trans (le_max_left _ _))
      ((hMB t (Ioo_subset_Icc_self ht)).trans (le_max_right _ _))).lipschitzOnWith
  have hfd : ∀ t ∈ Ioo δ b, HasDerivAt (fun t => (1 * a t, 1 * deriv a t))
      (odeFieldO c t (1 * a t, 1 * deriv a t)) t :=
    fun t ht => hasDerivAt_systemO ha hao 1 (hδpos.trans ht.1)
  have hgd : ∀ t ∈ Ioo δ b, HasDerivAt (fun t => (k * W t, k * deriv W t))
      (odeFieldO c t (k * W t, k * deriv W t)) t :=
    fun t ht => hasDerivAt_systemO hW hWo k (hδpos.trans ht.1)
  have hfc : ContinuousOn (fun t => (1 * a t, 1 * deriv a t)) (Icc δ b) := fun t ht =>
    (hasDerivAt_systemO ha hao 1 (hsub ht)).continuousAt.continuousWithinAt
  have hgc : ContinuousOn (fun t => (k * W t, k * deriv W t)) (Icc δ b) := fun t ht =>
    (hasDerivAt_systemO hW hWo k (hsub ht)).continuousAt.continuousWithinAt
  have hinit : (1 * a v1, 1 * deriv a v1) = (k * W v1, k * deriv W v1) := by
    have h0 := hw v1 hv1pos
    ext
    · simp only [hk]; field_simp
    · simp only [hk]; field_simp; linear_combination (-1) * h0
  have := ODE_solution_unique_of_mem_Icc (s := fun _ => Set.univ) hlip ⟨hδ1, h1b⟩ hfc hfd
    (fun _ _ => Set.mem_univ _) hgc hgd (fun _ _ => Set.mem_univ _) hinit
  have h := congrArg Prod.fst (this ⟨hδ0.le, h0b.le⟩)
  simpa using h

/-- The Wronskian of a polynomially bounded and an exponentially decaying function, divided by `√v`, tends to `0`. -/
theorem tendsto_wronskian_zeroO {a W : ℝ → ℂ} {C₁ C₂ : ℝ} {M : ℕ}
    (ha : ∀ v : ℝ, 1 ≤ v → ‖a v‖ ≤ C₁ * v ^ M ∧ ‖deriv a v‖ ≤ C₁ * v ^ M)
    (hW : ∀ v : ℝ, 1 ≤ v → ‖W v‖ ≤ C₂ * Real.exp (-Real.pi * v) ∧
      ‖deriv W v‖ ≤ C₂ * Real.exp (-Real.pi * v)) :
    Tendsto (fun v => ((Real.sqrt v : ℝ) : ℂ)⁻¹ * (a v * deriv W v - deriv a v * W v)) atTop (𝓝 0) := by
  have h := tendsto_wronskian_zero ha hW
  rw [tendsto_zero_iff_norm_tendsto_zero] at h ⊢
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [eventually_ge_atTop 1] with v hv
  have hs : 1 ≤ Real.sqrt v := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hv
  rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg v)]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact (inv_le_one_of_one_le₀ hs).trans hs

end UniquenessO

end DirichletWeylBound.POS.Unit.Xi
