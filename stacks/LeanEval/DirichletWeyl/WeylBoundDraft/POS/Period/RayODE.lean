module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.ParamIntegralSmooth
public import LeanEval.DirichletWeyl.WeylBoundDraft.LegendreODEInitialUniqueness
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

set_option maxSynthPendingDepth 3

/-!
# POS shim period, R3: the angular ODE for the ray period of an abstract eigenfunction

Let `Φ(s,t) = G(e^t (s+i))` be the pull-back of a function `G` on `ℍ` to the (slope, hyperbolic arclength)
coordinates.  If `Δ G = -λ G` then (computation in `(x,y) = (e^t s, e^t)`)
`(1+s²) Φ_ss + 2 s Φ_s + ∂_t(Φ_t - Φ - 2 s Φ_s) = -λ Φ`.
Integrating over `t ∈ ℝ`, the total `t`-derivative drops out and the ray period `P(s) = ∫ Φ(s,t) dt`
satisfies the Legendre equation `(1+s²) P'' + 2 s P' + λ P = 0`.  Here we prove this for an abstract `Φ`
with locally uniform integrable domination of all `s`-derivatives.
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS.Period

open MeasureTheory Filter Set Function
open scoped ContDiff Topology

/-- Partial derivative in the slope variable. -/
def pS (f : ℝ → ℝ → ℂ) : ℝ → ℝ → ℂ := fun s t => deriv (fun s' => f s' t) s

/-- Partial derivative in the arclength variable. -/
def pT (f : ℝ → ℝ → ℂ) : ℝ → ℝ → ℂ := fun s t => deriv (fun t' => f s t') t

/-- Locally uniform (in `s`) domination by an integrable function of `t`. -/
def Dominated (g : ℝ → ℝ → ℂ) : Prop :=
  ∀ R : ℝ, ∃ bd : ℝ → ℝ, Integrable bd ∧ ∀ s, |s| ≤ R → ∀ t, ‖g s t‖ ≤ bd t

lemma pS_eq_fderiv {f : ℝ → ℝ → ℂ} (hf : ContDiff ℝ ∞ (uncurry f)) (s t : ℝ) :
    pS f s t = fderiv ℝ (uncurry f) (s, t) ((1 : ℝ), (0 : ℝ)) := by
  have h1 : HasDerivAt (fun s' : ℝ => (s', t)) ((1 : ℝ), (0 : ℝ)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
  have h2 := ((hf.differentiable (by simp)) (s, t)).hasFDerivAt.comp_hasDerivAt s h1
  exact h2.deriv

lemma pT_eq_fderiv {f : ℝ → ℝ → ℂ} (hf : ContDiff ℝ ∞ (uncurry f)) (s t : ℝ) :
    pT f s t = fderiv ℝ (uncurry f) (s, t) ((0 : ℝ), (1 : ℝ)) := by
  have h1 : HasDerivAt (fun t' : ℝ => (s, t')) ((0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
  have h2 := ((hf.differentiable (by simp)) (s, t)).hasFDerivAt.comp_hasDerivAt t h1
  exact h2.deriv

lemma contDiff_pS {f : ℝ → ℝ → ℂ} (hf : ContDiff ℝ ∞ (uncurry f)) : ContDiff ℝ ∞ (uncurry (pS f)) := by
  have : uncurry (pS f) = fun p => fderiv ℝ (uncurry f) p ((1 : ℝ), (0 : ℝ)) := by
    funext p; exact pS_eq_fderiv hf p.1 p.2
  rw [this]
  exact (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma contDiff_pT {f : ℝ → ℝ → ℂ} (hf : ContDiff ℝ ∞ (uncurry f)) : ContDiff ℝ ∞ (uncurry (pT f)) := by
  have : uncurry (pT f) = fun p => fderiv ℝ (uncurry f) p ((0 : ℝ), (1 : ℝ)) := by
    funext p; exact pT_eq_fderiv hf p.1 p.2
  rw [this]
  exact (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma continuous_left {f : ℝ → ℝ → ℂ} (hf : ContDiff ℝ ∞ (uncurry f)) (s : ℝ) : Continuous (f s) :=
  hf.continuous.comp (Continuous.prodMk_right s)

lemma contDiff_right {f : ℝ → ℝ → ℂ} (hf : ContDiff ℝ ∞ (uncurry f)) (t : ℝ) :
    ContDiff ℝ ∞ (fun s => f s t) := hf.comp (contDiff_id.prodMk contDiff_const)

lemma contDiff_left {f : ℝ → ℝ → ℂ} (hf : ContDiff ℝ ∞ (uncurry f)) (s : ℝ) :
    ContDiff ℝ ∞ (f s) := hf.comp (contDiff_const.prodMk contDiff_id)

lemma abs_le_of_mem_ball {s x : ℝ} (hx : x ∈ Metric.ball s 1) : |x| ≤ |s| + 1 := by
  rw [Metric.mem_ball, Real.dist_eq] at hx
  calc |x| = |s + (x - s)| := by ring_nf
    _ ≤ |s| + |x - s| := abs_add_le _ _
    _ ≤ |s| + 1 := by linarith

lemma Dominated.integrable {g : ℝ → ℝ → ℂ} (hg : Dominated g) (hc : ∀ s, Continuous (g s)) (s : ℝ) :
    Integrable (g s) := by
  obtain ⟨b, hb, hb'⟩ := hg |s|
  exact hb.mono' (hc s).aestronglyMeasurable (Eventually.of_forall fun t => hb' s le_rfl t)

lemma hasDerivAt_integral_param (f : ℝ → ℝ → ℂ) (hf : ContDiff ℝ ∞ (uncurry f))
    (h0 : Dominated f) (h1 : Dominated (pS f)) (s : ℝ) :
    HasDerivAt (fun s => ∫ t, f s t) (∫ t, pS f s t) s := by
  obtain ⟨b0, hb0, hb0'⟩ := h0 (|s| + 1)
  obtain ⟨b1, hb1, hb1'⟩ := h1 (|s| + 1)
  have hc : ∀ s, Continuous (f s) := continuous_left hf
  have hc1 : ∀ s, Continuous (pS f s) := continuous_left (contDiff_pS hf)
  have hball : ∀ x ∈ Metric.ball s 1, |x| ≤ |s| + 1 := fun x hx => abs_le_of_mem_ball hx
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := pS f) (s := Metric.ball s 1) (bound := b1)
    (Metric.ball_mem_nhds s one_pos) (Eventually.of_forall fun x => (hc x).aestronglyMeasurable) ?_
    (hc1 s).aestronglyMeasurable ?_ hb1 ?_).2
  · exact hb0.mono' (hc s).aestronglyMeasurable
      (Eventually.of_forall fun t => hb0' s (by linarith [abs_nonneg s]) t)
  · exact Eventually.of_forall fun t x hx => hb1' x (hball x hx) t
  · refine Eventually.of_forall fun t x _ => ?_
    exact ((contDiff_right hf t).differentiable (by simp) x).hasDerivAt

/-- **Abstract angular ODE.** -/
theorem rayPeriod_ode_abstract (Φ : ℝ → ℝ → ℂ) (lam : ℝ) (hΦ : ContDiff ℝ ∞ (uncurry Φ))
    (hdom : ∀ k : ℕ, Dominated (fun s t => iteratedDeriv k (fun s' => Φ s' t) s))
    (hpde : ∀ s t, ((1 + s ^ 2 : ℝ) : ℂ) * pS (pS Φ) s t + (2 * s : ℂ) * pS Φ s t +
      pT (fun s t => pT Φ s t - Φ s t - 2 * s * pS Φ s t) s t = -(lam : ℂ) * Φ s t)
    (hlim : ∀ s, Tendsto (fun t => pT Φ s t - Φ s t - 2 * s * pS Φ s t) atTop (𝓝 0) ∧
      Tendsto (fun t => pT Φ s t - Φ s t - 2 * s * pS Φ s t) atBot (𝓝 0)) :
    ContDiff ℝ ∞ (fun s => ∫ t, Φ s t) ∧
      LegendreODEInitialUniqueness.Equation lam (fun s => ∫ t, Φ s t) := by
  have d0 : Dominated Φ := by simpa using hdom 0
  have d1 : Dominated (pS Φ) := by
    have e : pS Φ = fun s t => iteratedDeriv 1 (fun s' => Φ s' t) s := by
      funext s t; simp [pS, iteratedDeriv_one]
    rw [e]; exact hdom 1
  have d2 : Dominated (pS (pS Φ)) := by
    have e : pS (pS Φ) = fun s t => iteratedDeriv 2 (fun s' => Φ s' t) s := by
      funext s t; simp [pS, iteratedDeriv_succ, iteratedDeriv_one]
    rw [e]; exact hdom 2
  have h1 : ∀ s, HasDerivAt (fun s => ∫ t, Φ s t) (∫ t, pS Φ s t) s :=
    hasDerivAt_integral_param Φ hΦ d0 d1
  have h2 : ∀ s, HasDerivAt (fun s => ∫ t, pS Φ s t) (∫ t, pS (pS Φ) s t) s :=
    hasDerivAt_integral_param (pS Φ) (contDiff_pS hΦ) d1 d2
  refine ⟨?_, ?_⟩
  · refine contDiff_infty.mpr fun n => ?_
    rw [← contDiffOn_univ]
    refine contDiffOn_integral_of_bound (μ := volume) isOpen_univ n ℂ Φ ?_ ?_ ?_
    · intro x _; exact (continuous_left hΦ x).aestronglyMeasurable
    · exact Eventually.of_forall fun t => ((contDiff_right hΦ t).of_le (by simp)).contDiffOn
    · intro x₀ _
      refine ⟨1, one_pos, subset_univ _, fun k _ => ?_⟩
      obtain ⟨bd, hbd, hb⟩ := hdom k (|x₀| + 1)
      refine ⟨bd, hbd, Eventually.of_forall fun t x hx => ?_⟩
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      exact hb x (abs_le_of_mem_ball hx) t
  · intro s
    have e1 : deriv (fun s => ∫ t, Φ s t) = fun s => ∫ t, pS Φ s t := funext fun s => (h1 s).deriv
    have e2 : deriv (fun s => ∫ t, pS Φ s t) s = ∫ t, pS (pS Φ) s t := (h2 s).deriv
    rw [e1, e2]
    set Hf : ℝ → ℝ → ℂ := fun s t => pT Φ s t - Φ s t - 2 * s * pS Φ s t with hHf
    have hHs : ContDiff ℝ ∞ (uncurry Hf) := by
      have a1 := contDiff_pT hΦ
      have a2 := contDiff_pS hΦ
      have a3 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (2 : ℂ) * (p.1 : ℂ)) :=
        contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst)
      show ContDiff ℝ ∞ (fun p : ℝ × ℝ => pT Φ p.1 p.2 - Φ p.1 p.2 - (2 : ℂ) * (p.1 : ℂ) * pS Φ p.1 p.2)
      exact (a1.sub hΦ).sub (a3.mul a2)
    have hd : ∀ t, HasDerivAt (Hf s) (pT Hf s t) t := by
      intro t
      exact (((contDiff_left hHs s).differentiable (by simp)) t).hasDerivAt
    have i0 := d0.integrable (continuous_left hΦ) s
    have i1 := d1.integrable (continuous_left (contDiff_pS hΦ)) s
    have i2 := d2.integrable (continuous_left (contDiff_pS (contDiff_pS hΦ))) s
    have hT : pT Hf s = fun t => -(lam : ℂ) * Φ s t - (((1 + s ^ 2 : ℝ) : ℂ) * pS (pS Φ) s t +
        (2 * s : ℂ) * pS Φ s t) := by
      funext t; linear_combination hpde s t
    have iT : Integrable (pT Hf s) := by
      rw [hT]; exact (i0.const_mul _).sub ((i2.const_mul _).add (i1.const_mul _))
    have z : ∫ t, pT Hf s t = 0 := by
      have := integral_of_hasDerivAt_of_tendsto hd iT (hlim s).2 (hlim s).1
      simpa using this
    have hsum : ∫ t, (((1 + s ^ 2 : ℝ) : ℂ) * pS (pS Φ) s t + (2 * s : ℂ) * pS Φ s t + pT Hf s t) =
        ∫ t, -(lam : ℂ) * Φ s t := by
      congr 1; funext t; exact hpde s t
    have iA : Integrable (fun t => ((1 + s ^ 2 : ℝ) : ℂ) * pS (pS Φ) s t + (2 * s : ℂ) * pS Φ s t) :=
      (i2.const_mul _).add (i1.const_mul _)
    rw [integral_add iA iT, integral_add (i2.const_mul _) (i1.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, z] at hsum
    linear_combination hsum

end DirichletWeylBound.POS.Period
