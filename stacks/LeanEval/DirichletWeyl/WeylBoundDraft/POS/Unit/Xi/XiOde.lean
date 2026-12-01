module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.Defs
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.Whittaker
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaKernelDifferential
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.Deriv.Prod

set_option maxSynthPendingDepth 3

/-!
# The `u`-Fourier coefficient of a weight-`1/2` eigenfunction solves the Whittaker ODE

Generic analysis for `xi_ode`: for `G : ℍ → ℂ` with `G(τ+1) = e(μ) G(τ)` and
`weightedDelta (1/2) G = c G`, the coefficient `a(v) = ∫₀¹ e(−μu) G(u+iv) du` is `C²` on `(0,∞)` and
`−v² a'' + (4π²μ²v² − πμ v) a − (v/2) a' = c a`.
-/

@[expose] public section

noncomputable section

namespace DirichletWeylBound.POS.Unit.Xi

open MeasureTheory Set Filter Topology
open TernaryThetaCosetTranslation (e)

/-- The open upper half plane in `ℝ × ℝ`. -/
def Sup : Set (ℝ × ℝ) := {p | 0 < p.2}

lemma isOpen_Sup : IsOpen Sup := isOpen_lt continuous_const continuous_snd

lemma mem_Sup {u v : ℝ} : (u, v) ∈ Sup ↔ 0 < v := Iff.rfl

/-- Directional derivative of a function on `ℝ × ℝ`. -/
def Dd (d : ℝ × ℝ) (f : ℝ × ℝ → ℂ) : ℝ × ℝ → ℂ := fun p => fderiv ℝ f p d

lemma contDiffOn_Dd {f : ℝ × ℝ → ℂ} {k m : WithTop ℕ∞} (h : ContDiffOn ℝ k f Sup) (hk : m + 1 ≤ k)
    (d : ℝ × ℝ) : ContDiffOn ℝ m (Dd d f) Sup :=
  (h.fderiv_of_isOpen isOpen_Sup hk).clm_apply contDiffOn_const

lemma continuous_e : Continuous e := by unfold e; fun_prop

lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  rw [show (((2 * Real.pi * x : ℝ) : ℂ)) * Complex.I = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I from rfl]
  exact Complex.norm_exp_ofReal_mul_I _

lemma hasDerivAt_fst {f : ℝ × ℝ → ℂ} (h : ContDiffOn ℝ 1 f Sup) {u v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun t => f (t, v)) (Dd (1, 0) f (u, v)) u := by
  have hd : DifferentiableAt ℝ f (u, v) :=
    (h.differentiableOn (by norm_num)).differentiableAt (isOpen_Sup.mem_nhds (mem_Sup.2 hv))
  have h1 : HasDerivAt (fun t : ℝ => ((t, v) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) u :=
    (hasDerivAt_id u).prodMk (hasDerivAt_const u v)
  exact hd.hasFDerivAt.comp_hasDerivAt u h1

lemma hasDerivAt_snd {f : ℝ × ℝ → ℂ} (h : ContDiffOn ℝ 1 f Sup) {u v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun t => f (u, t)) (Dd (0, 1) f (u, v)) v := by
  have hd : DifferentiableAt ℝ f (u, v) :=
    (h.differentiableOn (by norm_num)).differentiableAt (isOpen_Sup.mem_nhds (mem_Sup.2 hv))
  have h1 : HasDerivAt (fun t : ℝ => ((u, t) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) v :=
    (hasDerivAt_const v u).prodMk (hasDerivAt_id v)
  exact hd.hasFDerivAt.comp_hasDerivAt v h1

lemma exists_bound {f : ℝ × ℝ → ℂ} (h : ContinuousOn f Sup) {v₀ : ℝ} (hv : 0 < v₀) :
    ∃ C, ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (v₀ / 2) (2 * v₀), ‖f (u, v)‖ ≤ C := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (v₀ / 2) (2 * v₀)) := isCompact_Icc.prod isCompact_Icc
  have hsub : Icc (0 : ℝ) 1 ×ˢ Icc (v₀ / 2) (2 * v₀) ⊆ Sup := by
    rintro ⟨u, v⟩ ⟨_, h1, _⟩
    exact mem_Sup.2 (by simp only at h1; linarith)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (h.mono hsub)
  exact ⟨C, fun u hu v hv => hC (u, v) ⟨hu, hv⟩⟩

lemma contOn_param {f : ℝ × ℝ → ℂ} (h : ContinuousOn f Sup) {μ v : ℝ} (hv : 0 < v) :
    ContinuousOn (fun u => e (-μ * u) * f (u, v)) (Icc (0 : ℝ) 1) := by
  refine (continuous_e.comp (by fun_prop)).continuousOn.mul ?_
  exact h.comp (by fun_prop : Continuous fun u : ℝ => (u, v)).continuousOn
    (fun u _ => mem_Sup.2 hv)

lemma aesm_param {f : ℝ × ℝ → ℂ} (h : ContinuousOn f Sup) {μ v : ℝ} (hv : 0 < v) :
    AEStronglyMeasurable (fun u => e (-μ * u) * f (u, v)) (volume.restrict (Ioc (0 : ℝ) 1)) :=
  ((contOn_param h hv).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc

lemma integrable_param {f : ℝ × ℝ → ℂ} (h : ContinuousOn f Sup) {μ v : ℝ} (hv : 0 < v) :
    Integrable (fun u => e (-μ * u) * f (u, v)) (volume.restrict (Ioc (0 : ℝ) 1)) :=
  ((contOn_param h hv).integrableOn_Icc).mono_set Ioc_subset_Icc_self

/-- Differentiation under the integral sign for the `e(−μu)`-twisted `u`-integral. -/
lemma hasDerivAt_param {f : ℝ × ℝ → ℂ} (h : ContDiffOn ℝ 1 f Sup) (μ : ℝ) {v₀ : ℝ} (hv : 0 < v₀) :
    HasDerivAt (fun v => ∫ u in Ioc (0 : ℝ) 1, e (-μ * u) * f (u, v))
      (∫ u in Ioc (0 : ℝ) 1, e (-μ * u) * Dd (0, 1) f (u, v₀)) v₀ := by
  have hDc : ContinuousOn (Dd (0, 1) f) Sup := (contDiffOn_Dd h (m := 0) (by simp) _).continuousOn
  obtain ⟨C, hC⟩ := exists_bound hDc hv
  have hball : Metric.ball v₀ (v₀ / 2) ⊆ Icc (v₀ / 2) (2 * v₀) := by
    intro x hx
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
    exact ⟨by linarith, by linarith⟩
  have hpos : ∀ x ∈ Metric.ball v₀ (v₀ / 2), 0 < x := by
    intro x hx
    have := hball hx
    have := this.1
    linarith
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioc (0 : ℝ) 1))
    (s := Metric.ball v₀ (v₀ / 2)) (bound := fun _ => C)
    (F := fun v u => e (-μ * u) * f (u, v)) (F' := fun v u => e (-μ * u) * Dd (0, 1) f (u, v))
    (x₀ := v₀) (Metric.ball_mem_nhds v₀ (by positivity)) ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [isOpen_Ioi.mem_nhds hv] with x hx
    exact aesm_param h.continuousOn hx
  · exact integrable_param h.continuousOn hv
  · exact aesm_param hDc hv
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu x hx
    rw [norm_mul, norm_e, one_mul]
    exact hC u ⟨hu.1.le, hu.2⟩ x (hball hx)
  · exact integrable_const _
  · filter_upwards with u x hx
    exact (hasDerivAt_snd h (hpos x hx)).const_mul _

/-- Continuity of the twisted `u`-integral in the parameter. -/
lemma continuousAt_param {f : ℝ × ℝ → ℂ} (h : ContinuousOn f Sup) (μ : ℝ) {v₀ : ℝ} (hv : 0 < v₀) :
    ContinuousAt (fun v => ∫ u in Ioc (0 : ℝ) 1, e (-μ * u) * f (u, v)) v₀ := by
  obtain ⟨C, hC⟩ := exists_bound h hv
  have hnhds : Icc (v₀ / 2) (2 * v₀) ∈ 𝓝 v₀ :=
    Icc_mem_nhds (by linarith) (by linarith)
  refine continuousAt_of_dominated (μ := volume.restrict (Ioc (0 : ℝ) 1)) (bound := fun _ => C) ?_ ?_
    (integrable_const _) ?_
  · filter_upwards [isOpen_Ioi.mem_nhds hv] with x hx
    exact aesm_param h hx
  · filter_upwards [hnhds] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [norm_mul, norm_e, one_mul]
    exact hC u ⟨hu.1.le, hu.2⟩ x hx
  · filter_upwards with u
    refine continuous_e.continuousAt.comp (by fun_prop) |>.mul ?_
    exact (h.continuousAt (isOpen_Sup.mem_nhds (mem_Sup.2 hv))).comp
      (by fun_prop : Continuous fun v : ℝ => (u, v)).continuousAt

lemma hasDerivAt_e (μ u : ℝ) :
    HasDerivAt (fun u : ℝ => e (-μ * u)) ((-(2 * Real.pi * Complex.I * μ)) * e (-μ * u)) u := by
  have hfun : (fun u : ℝ => e (-μ * u)) =
      fun u : ℝ => Complex.exp ((-(2 * Real.pi * Complex.I * μ)) * (u : ℂ)) := by
    funext u; unfold e; congr 1; push_cast; ring
  rw [hfun]
  have h1 : HasDerivAt (fun z : ℂ => Complex.exp ((-(2 * Real.pi * Complex.I * μ)) * z))
      (Complex.exp ((-(2 * Real.pi * Complex.I * μ)) * (u : ℂ)) * (-(2 * Real.pi * Complex.I * μ)))
      (u : ℂ) := by
    have := ((hasDerivAt_id (u : ℂ)).const_mul (-(2 * Real.pi * Complex.I * μ))).cexp
    simpa using this
  have h2 := h1.comp_ofReal
  have h3 : Complex.exp ((-(2 * Real.pi * Complex.I * μ)) * (u : ℂ)) = e (-μ * u) := by
    unfold e; congr 1; push_cast; ring
  rw [h3] at h2
  convert h2 using 1
  ring

/-- Integration by parts on `[0,1]` against the character `e(−μu)` for a `μ`-quasi-periodic function. -/
lemma integral_by_parts_per {φ φ' : ℝ → ℂ} (μ : ℝ) (hφ : ∀ u, HasDerivAt φ (φ' u) u)
    (hφ' : Continuous φ') (hper : φ 1 = e μ * φ 0) :
    ∫ u in Ioc (0 : ℝ) 1, e (-μ * u) * φ' u =
      (2 * Real.pi * Complex.I * μ) * ∫ u in Ioc (0 : ℝ) 1, e (-μ * u) * φ u := by
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun u => (hφ u).continuousAt
  rw [← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_mul_deriv_eq_deriv_mul (u' := fun u => (-(2 * Real.pi * Complex.I * μ)) * e (-μ * u))
      (fun x _ => hasDerivAt_e μ x) (fun x _ => hφ x)
      (by exact (Continuous.intervalIntegrable (by have := continuous_e; fun_prop) _ _))
      (hφ'.intervalIntegrable _ _)]
  have hb : e (-μ * 1) * φ 1 - e (-μ * 0) * φ 0 = 0 := by
    rw [hper, ← mul_assoc, ← TernaryThetaCosetTranslation.e_add]
    simp [e]
  rw [hb, zero_sub]
  simp_rw [mul_assoc]
  rw [intervalIntegral.integral_const_mul]
  ring

lemma contDiffOn_two_of {A A1 A2 : ℝ → ℂ} (h1 : ∀ v ∈ Ioi (0 : ℝ), HasDerivAt A (A1 v) v)
    (h2 : ∀ v ∈ Ioi (0 : ℝ), HasDerivAt A1 (A2 v) v) (h3 : ContinuousOn A2 (Ioi 0)) :
    ContDiffOn ℝ 2 A (Ioi 0) ∧ (∀ v ∈ Ioi (0 : ℝ), deriv A v = A1 v) ∧
      (∀ v ∈ Ioi (0 : ℝ), deriv (deriv A) v = A2 v) := by
  have hs : IsOpen (Ioi (0 : ℝ)) := isOpen_Ioi
  have hd : ∀ v ∈ Ioi (0 : ℝ), deriv A v = A1 v := fun v hv => (h1 v hv).deriv
  have hdd : ∀ v ∈ Ioi (0 : ℝ), deriv A1 v = A2 v := fun v hv => (h2 v hv).deriv
  have hdA : DifferentiableOn ℝ A (Ioi 0) := fun v hv => (h1 v hv).differentiableAt.differentiableWithinAt
  have hdA1 : DifferentiableOn ℝ A1 (Ioi 0) := fun v hv => (h2 v hv).differentiableAt.differentiableWithinAt
  have c1 : ContDiffOn ℝ 1 A1 (Ioi 0) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from by norm_num, contDiffOn_succ_iff_deriv_of_isOpen hs]
    refine ⟨hdA1, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact h3.congr (fun v hv => hdd v hv)
  have c2 : ContDiffOn ℝ 2 A (Ioi 0) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from by norm_num, contDiffOn_succ_iff_deriv_of_isOpen hs]
    exact ⟨hdA, by simp, c1.congr hd⟩
  refine ⟨c2, hd, fun v hv => ?_⟩
  have hev : deriv A =ᶠ[𝓝 v] A1 := by
    filter_upwards [hs.mem_nhds hv] with w hw using hd w hw
  rw [hev.deriv_eq]
  exact hdd v hv

lemma weightLap_eq {Ψ : ℝ × ℝ → ℂ} (h : ContDiffOn ℝ 2 Ψ Sup) {u v : ℝ} (hv : 0 < v) :
    TernaryThetaSummandDifferential.weightLap (1 / 2) (fun u v => Ψ (u, v)) u v =
      -(v : ℂ) ^ 2 * (Dd (1, 0) (Dd (1, 0) Ψ) (u, v) + Dd (0, 1) (Dd (0, 1) Ψ) (u, v)) +
        Complex.I * (1 / 2 : ℂ) * v * Dd (1, 0) Ψ (u, v) - (1 / 2 : ℂ) * v * Dd (0, 1) Ψ (u, v) := by
  have h1 : ContDiffOn ℝ 1 Ψ Sup := h.of_le (by norm_num)
  have hΨ1 : ∀ d, ContDiffOn ℝ 1 (Dd d Ψ) Sup := fun d => contDiffOn_Dd h (m := 1) (by norm_num) d
  have d1 : ∀ t, deriv (fun s => Ψ (s, v)) t = Dd (1, 0) Ψ (t, v) := fun t => (hasDerivAt_fst h1 hv).deriv
  have e1 : deriv (fun s => Ψ (s, v)) = fun t => Dd (1, 0) Ψ (t, v) := funext d1
  have e2 : deriv (fun t => Ψ (u, t)) =ᶠ[𝓝 v] fun t => Dd (0, 1) Ψ (u, t) := by
    filter_upwards [isOpen_Ioi.mem_nhds hv] with t ht using (hasDerivAt_snd h1 ht).deriv
  unfold TernaryThetaSummandDifferential.weightLap
  rw [e1, e2.deriv_eq, (hasDerivAt_fst (hΨ1 _) hv).deriv, (hasDerivAt_snd (hΨ1 _) hv).deriv,
    (hasDerivAt_snd h1 hv).deriv]
  push_cast
  ring

/-- **The `μ`-th `u`-Fourier coefficient of a weight-`1/2` Laplacian eigenfunction solves the Whittaker ODE.** -/
theorem fourier_coeff_ode {Ψ : ℝ × ℝ → ℂ} {μ : ℝ} {c : ℂ} (h : ContDiffOn ℝ 2 Ψ Sup)
    (hper : ∀ u v : ℝ, 0 < v → Ψ (u + 1, v) = e μ * Ψ (u, v))
    (heig : ∀ u v : ℝ, 0 < v →
      TernaryThetaSummandDifferential.weightLap (1 / 2) (fun u v => Ψ (u, v)) u v = c * Ψ (u, v)) :
    ContDiffOn ℝ 2 (fun v => ∫ u in Ioc (0 : ℝ) 1, e (-μ * u) * Ψ (u, v)) (Ioi 0) ∧
      ∀ v : ℝ, 0 < v →
        -(v : ℂ) ^ 2 * deriv (deriv (fun v => ∫ u in Ioc (0 : ℝ) 1, e (-μ * u) * Ψ (u, v))) v +
          (4 * Real.pi ^ 2 * μ ^ 2 * (v : ℂ) ^ 2 - Real.pi * μ * v) *
            (∫ u in Ioc (0 : ℝ) 1, e (-μ * u) * Ψ (u, v)) -
          (v : ℂ) / 2 * deriv (fun v => ∫ u in Ioc (0 : ℝ) 1, e (-μ * u) * Ψ (u, v)) v -
          c * (∫ u in Ioc (0 : ℝ) 1, e (-μ * u) * Ψ (u, v)) = 0 := by
  have h1 : ContDiffOn ℝ 1 Ψ Sup := h.of_le (by norm_num)
  have hΨ1 : ∀ d, ContDiffOn ℝ 1 (Dd d Ψ) Sup := fun d => contDiffOn_Dd h (m := 1) (by norm_num) d
  have hΨ0 : ∀ d, ContinuousOn (Dd d (Dd (0, 1) Ψ)) Sup := fun d =>
    (contDiffOn_Dd (hΨ1 (0, 1)) (m := 0) (by norm_num) d).continuousOn
  set A : ℝ → ℂ := fun v => ∫ u in Ioc (0 : ℝ) 1, e (-μ * u) * Ψ (u, v) with hA
  set A1 : ℝ → ℂ := fun v => ∫ u in Ioc (0 : ℝ) 1, e (-μ * u) * Dd (0, 1) Ψ (u, v) with hA1
  set A2 : ℝ → ℂ := fun v => ∫ u in Ioc (0 : ℝ) 1, e (-μ * u) * Dd (0, 1) (Dd (0, 1) Ψ) (u, v) with hA2
  have hd1 : ∀ v ∈ Ioi (0 : ℝ), HasDerivAt A (A1 v) v := fun v hv => hasDerivAt_param h1 μ hv
  have hd2 : ∀ v ∈ Ioi (0 : ℝ), HasDerivAt A1 (A2 v) v := fun v hv => hasDerivAt_param (hΨ1 (0, 1)) μ hv
  have hc2 : ContinuousOn A2 (Ioi 0) := fun v hv =>
    (continuousAt_param (hΨ0 (0, 1)) μ hv).continuousWithinAt
  obtain ⟨hC2, hdA, hdA1⟩ := contDiffOn_two_of hd1 hd2 hc2
  refine ⟨hC2, fun v hv => ?_⟩
  have hv' : (v : ℝ) ∈ Ioi (0 : ℝ) := hv
  rw [hdA1 v hv', hdA v hv']
  -- the `u`-derivatives
  have hper' : ∀ u, Dd (1, 0) Ψ (u + 1, v) = e μ * Dd (1, 0) Ψ (u, v) := by
    intro u
    have h3 : HasDerivAt (fun x => Ψ (x + 1, v)) (Dd (1, 0) Ψ (u + 1, v)) u :=
      (hasDerivAt_fst h1 hv).comp_add_const u 1
    have h4 : HasDerivAt (fun x => Ψ (x + 1, v)) (e μ * Dd (1, 0) Ψ (u, v)) u := by
      have : (fun x => Ψ (x + 1, v)) = fun x => e μ * Ψ (x, v) := funext fun x => hper x v hv
      rw [this]
      exact (hasDerivAt_fst h1 hv).const_mul _
    exact h3.unique h4
  have hcu : Continuous fun u : ℝ => Dd (1, 0) Ψ (u, v) :=
    (hΨ1 (1, 0)).continuousOn.comp_continuous (by fun_prop) (fun u => mem_Sup.2 hv)
  have hcuu : Continuous fun u : ℝ => Dd (1, 0) (Dd (1, 0) Ψ) (u, v) :=
    (contDiffOn_Dd (hΨ1 (1, 0)) (m := 0) (by norm_num) (1, 0)).continuousOn.comp_continuous
      (by fun_prop) (fun u => mem_Sup.2 hv)
  have hB1 : ∫ u in Ioc (0 : ℝ) 1, e (-μ * u) * Dd (1, 0) Ψ (u, v) =
      (2 * Real.pi * Complex.I * μ) * A v :=
    integral_by_parts_per μ (fun u => hasDerivAt_fst h1 hv) hcu (by simpa using hper 0 v hv)
  have hB2 : ∫ u in Ioc (0 : ℝ) 1, e (-μ * u) * Dd (1, 0) (Dd (1, 0) Ψ) (u, v) =
      (2 * Real.pi * Complex.I * μ) * ∫ u in Ioc (0 : ℝ) 1, e (-μ * u) * Dd (1, 0) Ψ (u, v) :=
    integral_by_parts_per μ (fun u => hasDerivAt_fst (hΨ1 (1, 0)) hv) hcuu (by simpa using hper' 0)
  -- integrate the eigenvalue equation
  have hcont : ∀ d, ContinuousOn (Dd d Ψ) Sup := fun d => (hΨ1 d).continuousOn
  have hi0 := integrable_param (f := Ψ) h1.continuousOn (μ := μ) hv
  have hi1 := integrable_param (f := Dd (1, 0) Ψ) (hcont _) (μ := μ) hv
  have hi2 := integrable_param (f := Dd (0, 1) Ψ) (hcont _) (μ := μ) hv
  have hi3 := integrable_param (f := Dd (1, 0) (Dd (1, 0) Ψ)) (contDiffOn_Dd (hΨ1 (1, 0)) (m := 0) (by norm_num) _).continuousOn (μ := μ) hv
  have hi4 := integrable_param (f := Dd (0, 1) (Dd (0, 1) Ψ)) (hΨ0 _) (μ := μ) hv
  have key : (fun u => e (-μ * u) * (c * Ψ (u, v))) = fun u =>
      (-(v : ℂ) ^ 2) * (e (-μ * u) * Dd (1, 0) (Dd (1, 0) Ψ) (u, v)) +
        (-(v : ℂ) ^ 2) * (e (-μ * u) * Dd (0, 1) (Dd (0, 1) Ψ) (u, v)) +
        (Complex.I * (1 / 2 : ℂ) * v) * (e (-μ * u) * Dd (1, 0) Ψ (u, v)) -
        ((1 / 2 : ℂ) * v) * (e (-μ * u) * Dd (0, 1) Ψ (u, v)) := by
    funext u
    rw [← heig u v hv, weightLap_eq h hv]
    ring
  have hint := congrArg (fun f => ∫ u in Ioc (0 : ℝ) 1, f u) key
  simp only at hint
  have j1 : Integrable (fun u => (-(v : ℂ) ^ 2) * (e (-μ * u) * Dd (1, 0) (Dd (1, 0) Ψ) (u, v)))
      (volume.restrict (Ioc (0 : ℝ) 1)) := hi3.const_mul _
  have j2 : Integrable (fun u => (-(v : ℂ) ^ 2) * (e (-μ * u) * Dd (0, 1) (Dd (0, 1) Ψ) (u, v)))
      (volume.restrict (Ioc (0 : ℝ) 1)) := hi4.const_mul _
  have j3 : Integrable (fun u => (Complex.I * (1 / 2 : ℂ) * v) * (e (-μ * u) * Dd (1, 0) Ψ (u, v)))
      (volume.restrict (Ioc (0 : ℝ) 1)) := hi1.const_mul _
  have j4 : Integrable (fun u => ((1 / 2 : ℂ) * v) * (e (-μ * u) * Dd (0, 1) Ψ (u, v)))
      (volume.restrict (Ioc (0 : ℝ) 1)) := hi2.const_mul _
  have j12 : Integrable (fun u => (-(v : ℂ) ^ 2) * (e (-μ * u) * Dd (1, 0) (Dd (1, 0) Ψ) (u, v)) +
      (-(v : ℂ) ^ 2) * (e (-μ * u) * Dd (0, 1) (Dd (0, 1) Ψ) (u, v)))
      (volume.restrict (Ioc (0 : ℝ) 1)) := j1.add j2
  have j123 : Integrable (fun u => (-(v : ℂ) ^ 2) * (e (-μ * u) * Dd (1, 0) (Dd (1, 0) Ψ) (u, v)) +
      (-(v : ℂ) ^ 2) * (e (-μ * u) * Dd (0, 1) (Dd (0, 1) Ψ) (u, v)) +
      (Complex.I * (1 / 2 : ℂ) * v) * (e (-μ * u) * Dd (1, 0) Ψ (u, v)))
      (volume.restrict (Ioc (0 : ℝ) 1)) := j12.add j3
  rw [integral_sub j123 j4, integral_add j12 j3, integral_add j1 j2,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    hB2, hB1] at hint
  have hL : (∫ u in Ioc (0 : ℝ) 1, e (-μ * u) * (c * Ψ (u, v))) = c * A v := by
    rw [← integral_const_mul]; congr 1; funext u; ring
  rw [hL] at hint
  have hA' : A v = ∫ u in Ioc (0 : ℝ) 1, e (-μ * u) * Ψ (u, v) := rfl
  have hA1' : A1 v = ∫ u in Ioc (0 : ℝ) 1, e (-μ * u) * Dd (0, 1) Ψ (u, v) := rfl
  have hA2' : A2 v = ∫ u in Ioc (0 : ℝ) 1, e (-μ * u) * Dd (0, 1) (Dd (0, 1) Ψ) (u, v) := rfl
  have hI := Complex.I_sq
  linear_combination (-1 : ℂ) * hint + (4 * Real.pi ^ 2 * μ ^ 2 * (v : ℂ) ^ 2 - Real.pi * μ * v) * A v * hI

/-! ### Solutions of the Whittaker ODE form a vector space; rescaling -/

/-- `f` is a `C²` solution on `(0,∞)` of `whOp c f = 0`. -/
def WhSol (c : ℂ) (f : ℝ → ℂ) : Prop :=
  ContDiffOn ℝ 2 f (Ioi 0) ∧ ∀ v : ℝ, 0 < v → whOp c f v = 0

lemma diffAt_deriv_Ioi {f : ℝ → ℂ} (h : ContDiffOn ℝ 2 f (Ioi 0)) {v : ℝ}
    (hv : 0 < v) : DifferentiableAt ℝ f v ∧ DifferentiableAt ℝ (deriv f) v := by
  refine ⟨(h.differentiableOn (by norm_num) v hv).differentiableAt (isOpen_Ioi.mem_nhds hv), ?_⟩
  have := h.deriv_of_isOpen isOpen_Ioi (m := 1) (by norm_num)
  exact (this.differentiableOn (by norm_num) v hv).differentiableAt (isOpen_Ioi.mem_nhds hv)

lemma WhSol.add {c : ℂ} {f g : ℝ → ℂ} (hf : WhSol c f) (hg : WhSol c g) :
    WhSol c (fun v => f v + g v) := by
  refine ⟨hf.1.add hg.1, fun v hv => ?_⟩
  obtain ⟨f1, f2⟩ := diffAt_deriv_Ioi hf.1 hv
  obtain ⟨g1, g2⟩ := diffAt_deriv_Ioi hg.1 hv
  have hev : deriv (fun v => f v + g v) =ᶠ[𝓝 v] fun x => deriv f x + deriv g x := by
    filter_upwards [isOpen_Ioi.mem_nhds hv] with x hx
    obtain ⟨f1, -⟩ := diffAt_deriv_Ioi hf.1 hx
    obtain ⟨g1, -⟩ := diffAt_deriv_Ioi hg.1 hx
    exact deriv_add f1 g1
  have h1 := hf.2 v hv
  have h2 := hg.2 v hv
  unfold whOp at h1 h2 ⊢
  have d1 : deriv (fun x => deriv f x + deriv g x) v = deriv (deriv f) v + deriv (deriv g) v :=
    (f2.hasDerivAt.add g2.hasDerivAt).deriv
  have d2 : deriv (fun v => f v + g v) v = deriv f v + deriv g v := (f1.hasDerivAt.add g1.hasDerivAt).deriv
  rw [hev.deriv_eq, d1, d2]
  linear_combination h1 + h2

lemma WhSol.const_mul {c : ℂ} {f : ℝ → ℂ} (a : ℂ) (hf : WhSol c f) : WhSol c (fun v => a * f v) := by
  refine ⟨contDiffOn_const.mul hf.1, fun v hv => ?_⟩
  obtain ⟨f1, f2⟩ := diffAt_deriv_Ioi hf.1 hv
  have hev : deriv (fun v => a * f v) =ᶠ[𝓝 v] fun x => a * deriv f x := by
    filter_upwards [isOpen_Ioi.mem_nhds hv] with x hx
    obtain ⟨f1, -⟩ := diffAt_deriv_Ioi hf.1 hx
    exact deriv_const_mul a f1
  have h1 := hf.2 v hv
  unfold whOp at h1 ⊢
  rw [hev.deriv_eq, deriv_const_mul a f2, deriv_const_mul a f1]
  linear_combination a * h1

lemma WhSol.zero (c : ℂ) : WhSol c (fun _ => 0) := by
  refine ⟨contDiffOn_const, fun v hv => ?_⟩
  simp [whOp]

lemma WhSol.sum {ι : Type*} (s : Finset ι) {c : ℂ} {f : ι → ℝ → ℂ} (h : ∀ i ∈ s, WhSol c (f i)) :
    WhSol c (fun v => ∑ i ∈ s, f i v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using WhSol.zero c
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Rescaling `v ↦ k v` turns the frequency-`1/k` equation into the frequency-`1` equation. -/
lemma WhSol.scale {c : ℂ} {A : ℝ → ℂ} {k μ : ℝ} (hk : 0 < k) (hμ : μ = 1 / k)
    (hA : ContDiffOn ℝ 2 A (Ioi 0))
    (hode : ∀ w : ℝ, 0 < w →
      -(w : ℂ) ^ 2 * deriv (deriv A) w +
        (4 * Real.pi ^ 2 * (μ : ℂ) ^ 2 * (w : ℂ) ^ 2 - Real.pi * μ * w) * A w -
        (w : ℂ) / 2 * deriv A w - c * A w = 0) :
    WhSol c (fun v => A (k * v)) := by
  have hmaps : ∀ v : ℝ, 0 < v → 0 < k * v := fun v hv => mul_pos hk hv
  have hlin : ContDiff ℝ 2 (fun v : ℝ => k * v) := contDiff_const.mul contDiff_id
  refine ⟨hA.comp hlin.contDiffOn (fun v hv => hmaps v hv), fun v hv => ?_⟩
  have hd : ∀ x : ℝ, 0 < x → deriv (fun v => A (k * v)) x = k * deriv A (k * x) := by
    intro x hx
    obtain ⟨a1, -⟩ := diffAt_deriv_Ioi hA (hmaps x hx)
    have hl : HasDerivAt (fun x : ℝ => k * x) k x := by simpa using (hasDerivAt_id x).const_mul k
    have h0 := HasDerivAt.scomp (h := fun x : ℝ => k * x) x a1.hasDerivAt hl
    have h' : HasDerivAt (fun v => A (k * v)) ((k : ℂ) * deriv A (k * x)) x := by
      simpa [Function.comp_def, Complex.real_smul] using h0
    exact h'.deriv
  have hev : deriv (fun v => A (k * v)) =ᶠ[𝓝 v] fun x => k * deriv A (k * x) := by
    filter_upwards [isOpen_Ioi.mem_nhds hv] with x hx using hd x hx
  obtain ⟨-, a2⟩ := diffAt_deriv_Ioi hA (hmaps v hv)
  have hdd : deriv (fun x => k * deriv A (k * x)) v = k * (k * deriv (deriv A) (k * v)) := by
    have hl : HasDerivAt (fun x : ℝ => k * x) k v := by simpa using (hasDerivAt_id v).const_mul k
    have h0 := HasDerivAt.scomp (h := fun x : ℝ => k * x) v a2.hasDerivAt hl
    have h2 : HasDerivAt (fun x => deriv A (k * x)) ((k : ℂ) * deriv (deriv A) (k * v)) v := by
      simpa [Function.comp_def, Complex.real_smul] using h0
    exact (h2.const_mul (k : ℂ)).deriv
  have h := hode (k * v) (hmaps v hv)
  unfold whOp
  rw [hev.deriv_eq, hdd, hd v hv]
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  subst hμ
  push_cast at h ⊢
  have e1 : (1 / (k : ℂ)) ^ 2 * ((k : ℂ) * v) ^ 2 = (v : ℂ) ^ 2 := by field_simp
  have e2 : (1 / (k : ℂ)) * ((k : ℂ) * v) = (v : ℂ) := by field_simp
  linear_combination h - 4 * (Real.pi : ℂ) ^ 2 * A (k * v) * e1 + (Real.pi : ℂ) * A (k * v) * e2

end DirichletWeylBound.POS.Unit.Xi
