module
public import LeanEval.DirichletWeyl.WeylBoundDraft.HalfLineLaplace
public import LeanEval.DirichletWeyl.WeylBoundDraft.HalfLineFourierBoundary
import LeanEval.DirichletWeyl.WeylBoundDraft.L2FourierIntegral
import LeanEval.DirichletWeyl.WeylBoundDraft.DampedFourierLaplace
import Mathlib

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.BoundedChannelLaplaceBoundary
open Complex MeasureTheory Set Filter HalfLineL2Damping
open scoped Topology FourierTransform ComplexConjugate

/-- The genuine Laplace integral of an actual logarithmic L² class. -/
@[expose] def laplace (G : H) (s : ℂ) : ℂ :=
  ∫ r : ℝ, Complex.exp ((s - 1/2) * (r:ℂ)) * conj (G r)

lemma analytic_laplace (R : ℝ) (G : H) (hG : ∀ᵐ r ∂volume, R < r → G r = 0) :
    AnalyticOnNhd ℂ (laplace G) {s : ℂ | 1/2 < s.re} := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_re)
  intro s hs
  have hz : 0 < (s - 1/2).re := by change 1/2 < s.re at hs; simp; linarith
  exact ((HalfLineLaplace.differentiableAt_exponential R G hG hz).comp s
    (differentiableAt_id.sub_const (1/2:ℂ))).differentiableWithinAt

/-- Holomorphic uniqueness retains the real pole factor and cancels only away from it. -/
lemma eq_of_regularized (R : ℝ) (G : H) (hG : ∀ᵐ r ∂volume, R < r → G r = 0)
    (P Q : ℂ → ℂ) (hQ : AnalyticOnNhd ℂ Q {s : ℂ | 1/2 < s.re})
    (hQP : ∀ s, s ≠ 1 → Q s = (s - 1) * P s)
    (hP : ∀ s, 1 < s.re → laplace G s = P s)
    {s : ℂ} (hs : 1/2 < s.re) (hs1 : s ≠ 1) : laplace G s = P s := by
  have htwo : (2:ℂ) ∈ {s : ℂ | 1/2 < s.re} := by norm_num
  have he : (s - 1) * laplace G s = Q s := by
    apply AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      ((analyticOnNhd_id.sub analyticOnNhd_const).mul (analytic_laplace R G hG)) hQ
      (convex_halfSpace_gt Complex.reLm.isLinear (1/2:ℝ)).isPreconnected htwo ?_ hs
    refine Filter.eventually_of_mem (U := {u : ℂ | 1 < u.re}) ?_ (fun u hu => ?_)
    · exact (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num : 1 < (2:ℂ).re)
    · change (u - 1) * laplace G u = Q u
      rw [hP u hu, hQP u (by intro he; simp [he] at hu)]
  rw [hQP s hs1] at he
  exact mul_left_cancel₀ (sub_ne_zero.mpr hs1) he

/-- The subsequence argument requires only almost-everywhere pointwise convergence. -/
lemma ae_eq_of_tendsto (F : ℕ → H) (G : H) (U : ℕ → ℝ → ℂ) (g : ℝ → ℂ)
    (hF : Tendsto F atTop (𝓝 G)) (hU : ∀ n, (F n : ℝ → ℂ) =ᵐ[volume] U n)
    (hg : ∀ᵐ x ∂volume, Tendsto (fun n => U n x) atTop (𝓝 (g x))) :
    (G : ℝ → ℂ) =ᵐ[volume] g := by
  obtain ⟨ns, hns, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hF).exists_seq_tendsto_ae
  filter_upwards [hlim, ae_all_iff.mpr hU, hg] with x hx hux hgx
  apply tendsto_nhds_unique hx
  exact (hgx.comp hns.tendsto_atTop).congr' (Eventually.of_forall (fun n => (hux (ns n)).symm))

/-- Positive damping identifies the original Fourier class with the genuine Laplace boundary. -/
lemma fourier_ae_pair (R : ℝ) (G : H) (hG : ∀ᵐ r ∂volume, R < r → G r = 0)
    (P : ℂ → ℂ)
    (hP : ∀ s, 1/2 < s.re → s ≠ 1 → laplace G s = P s)
    (hc : ∀ t : ℝ, t ≠ 0 → ContinuousAt P ((1/2 + I * (t:ℂ)))) :
    (𝓕 G : H) =ᵐ[volume] fun t => conj (P ((1/2 + I * ((2 * Real.pi * t:ℝ):ℂ)))) := by
  let δ : ℕ → ℝ := fun k => 1 / ((k:ℝ) + 1)
  have hd : ∀ k, 0 < δ k := by intro k; dsimp [δ]; positivity
  have hdlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let U : ℕ → ℝ → ℂ := fun k t => (Real.exp (-δ k * R):ℂ) *
    conj (P ((1/2 + I * ((2 * Real.pi * t:ℝ):ℂ)) + (δ k:ℂ)))
  apply ae_eq_of_tendsto (fun k => 𝓕 (operator R (δ k) (hd k).le G)) (𝓕 G) U _
    (HalfLineFourierBoundary.tendsto_fourier R δ (fun k => (hd k).le) hdlim G)
  · intro k
    apply (L2FourierIntegral.fourier_ae _ (operator_integrable R (δ k) (hd k) G hG)).trans
    filter_upwards [show ∀ᵐ t : ℝ ∂volume, t ≠ 0 from by simp [ae_iff]] with t ht
    rw [Real.fourier_congr_ae (operator_exponential_ae R (δ k) (hd k).le G hG) t,
      DampedFourierLaplace.integral_eq]
    have htn : 2 * Real.pi * t ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) ht
    have hs1 : (1/2 + I * ((2 * Real.pi * t:ℝ):ℂ)) + (δ k:ℂ) ≠ 1 := by
      intro he
      have hi := congrArg Complex.im he
      simp at hi
      exact ht hi
    have hs : 1/2 < ((1/2 + I * ((2 * Real.pi * t:ℝ):ℂ)) + (δ k:ℂ)).re := by simp; exact hd k
    dsimp only [U]
    rw [← hP _ hs hs1]
    congr 2
    unfold laplace
    congr 1
    funext r
    congr 3
    push_cast
    ring
  · filter_upwards [show ∀ᵐ t : ℝ ∂volume, t ≠ 0 from by simp [ae_iff]] with t ht
    have htn : 2 * Real.pi * t ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) ht
    have hp : Tendsto (fun σ : ℝ => P ((1/2 + I * ((2 * Real.pi * t:ℝ):ℂ)) + (σ:ℂ))) (𝓝 0)
        (𝓝 (P ((1/2 + I * ((2 * Real.pi * t:ℝ):ℂ))))) := by
      apply (hc _ htn).tendsto.comp
      simpa using (show ContinuousAt (fun σ : ℝ => (1/2 + I * ((2 * Real.pi * t:ℝ):ℂ)) + (σ:ℂ)) 0 by fun_prop).tendsto
    have he : Tendsto (fun σ : ℝ => (Real.exp (-σ * R):ℂ)) (𝓝 0) (𝓝 (1:ℂ)) := by
      simpa using (show ContinuousAt (fun σ : ℝ => (Real.exp (-σ * R):ℂ)) 0 by fun_prop).tendsto
    simpa only [one_mul, U, Function.comp_def, Complex.star_def] using (he.mul hp.star).comp hdlim

end DirichletWeylBound.BoundedChannelLaplaceBoundary
