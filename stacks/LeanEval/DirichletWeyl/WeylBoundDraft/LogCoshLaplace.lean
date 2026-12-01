module

public import LeanEval.DirichletWeyl.WeylBoundDraft.LogCoshKernelBounds
public import LeanEval.DirichletWeyl.WeylBoundDraft.SchwartzCoshCancellation
public import Mathlib.Analysis.Calculus.ParametricIntegral

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.LogCoshLaplace
open Complex MeasureTheory Set LogCoshKernelBounds
open scoped SchwartzMap Topology

def integrand (j : ℕ) (c : ℝ) (g : 𝓢(ℝ,ℂ)) (r v : ℝ) : ℂ := (kernel j c r v:ℂ)*g v
def packet (j : ℕ) (c : ℝ) (g : 𝓢(ℝ,ℂ)) (r : ℝ) : ℂ := ∫ v : ℝ, integrand j c g r v

lemma norm_integrand (j : ℕ) (c : ℝ) (g : 𝓢(ℝ,ℂ)) (r v : ℝ) :
    ‖integrand j c g r v‖ = kernel j c r v*‖g v‖ := by
  rw [integrand, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg _ _ _ _)]

lemma continuous_integrand (j : ℕ) (c : ℝ) (g : 𝓢(ℝ,ℂ)) (r : ℝ) :
    Continuous (integrand j c g r) := by
  unfold integrand kernel amplitude
  fun_prop

lemma integrable_integrand (j : ℕ) (c : ℝ) (g : 𝓢(ℝ,ℂ)) (r : ℝ) :
    Integrable (integrand j c g r) := by
  apply (g.integrable.norm.const_mul (coefficient j)).mono' (continuous_integrand j c g r).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro v
  rw [norm_integrand]
  exact mul_le_mul_of_nonneg_right (kernel_bound _ _ _ _) (norm_nonneg _)

lemma hasDerivAt_integrand (j : ℕ) (c : ℝ) (g : 𝓢(ℝ,ℂ)) (r v : ℝ) :
    HasDerivAt (fun s => integrand j c g s v)
      ((j:ℂ)*integrand j c g r v-integrand (j+1) c g r v) r := by
  have H := ((hasDerivAt_kernel j c r v).ofReal_comp).mul_const (g v)
  refine H.congr_deriv ?_
  simp only [integrand]
  push_cast
  ring

/-- Actual global domination justifies every Euler derivative of the integral. -/
theorem hasDerivAt_packet (j : ℕ) (c : ℝ) (g : 𝓢(ℝ,ℂ)) (r : ℝ) :
    HasDerivAt (packet j c g) ((j:ℂ)*packet j c g r-packet (j+1) c g r) r := by
  let B : ℝ := (j:ℝ)*coefficient j+coefficient (j+1)
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun r v => integrand j c g r v)
    (F' := fun r v => (j:ℂ)*integrand j c g r v-integrand (j+1) c g r v)
    (bound := fun v => B*‖g v‖) (s := univ) (Filter.univ_mem : univ ∈ nhds r)
    (Filter.Eventually.of_forall (fun s => (continuous_integrand j c g s).aestronglyMeasurable))
    (integrable_integrand j c g r)
    (((continuous_integrand j c g r).const_mul (j:ℂ)).sub
      (continuous_integrand (j+1) c g r)).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun v s _ => by
      calc
        ‖(j:ℂ)*integrand j c g s v-integrand (j+1) c g s v‖ ≤
            ‖(j:ℂ)*integrand j c g s v‖+‖integrand (j+1) c g s v‖ := norm_sub_le _ _
        _ = (j:ℝ)*(kernel j c s v*‖g v‖)+kernel (j+1) c s v*‖g v‖ := by
          rw [norm_mul, Complex.norm_natCast, norm_integrand, norm_integrand]
        _ ≤ (j:ℝ)*(coefficient j*‖g v‖)+coefficient (j+1)*‖g v‖ := by
          gcongr <;> exact kernel_bound _ _ _ _
        _ = B*‖g v‖ := by dsimp [B]; ring))
    (g.integrable.norm.const_mul B)
    (Filter.Eventually.of_forall (fun v s _ => hasDerivAt_integrand j c g s v))
  have he : (∫v:ℝ,(j:ℂ)*integrand j c g r v-integrand (j+1) c g r v) =
      (j:ℂ)*packet j c g r-packet (j+1) c g r := by
    rw [integral_sub ((integrable_integrand j c g r).const_mul _) (integrable_integrand (j+1) c g r),
      integral_const_mul]
    rfl
  rw [he] at hd
  exact hd.2

lemma weighted_norm_le (N j : ℕ) (c : ℝ) (g : 𝓢(ℝ,ℂ)) (r B : ℝ)
    (hB : ∀ v : ℝ, (1+|r|)^N*kernel j c r v ≤ B*(1+|v|)^N) :
    (1+|r|)^N*‖packet j c g r‖ ≤ B*SchwartzCoshCancellation.moment N g := by
  calc
    _ ≤ (1+|r|)^N * ∫v:ℝ,‖integrand j c g r v‖ :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ = ∫v:ℝ,(1+|r|)^N*‖integrand j c g r v‖ := (integral_const_mul _ _).symm
    _ ≤ ∫v:ℝ,B*((1+|v|)^N*‖g v‖) := by
      apply integral_mono_ae ((integrable_integrand j c g r).norm.const_mul _)
        ((SchwartzCoshCancellation.integrable_moment N g).const_mul B)
      apply Filter.Eventually.of_forall
      intro v
      dsimp only
      rw [norm_integrand]
      nlinarith [mul_le_mul_of_nonneg_right (hB v) (norm_nonneg (g v))]
    _ = _ := integral_const_mul _ _

lemma packet_zero (c : ℝ) (g : 𝓢(ℝ,ℂ)) (r : ℝ) :
    packet 0 c g r = SchwartzCoshCancellation.laplace c g (Real.exp r) := by
  simp only [packet, integrand, kernel, amplitude, pow_zero, one_mul,
    SchwartzCoshCancellation.laplace, neg_mul]

lemma positive_index_weighted (N j : ℕ) {c : ℝ} (hc : 0≤c) (g : 𝓢(ℝ,ℂ)) :
    ∃ C : ℝ, 0≤C ∧ ∀ r : ℝ, (1+|r|)^N*‖packet (j+1) c g r‖ ≤ C := by
  obtain ⟨B,hB,hK⟩ := global_weighted N j hc
  exact ⟨B*SchwartzCoshCancellation.moment N g,
    mul_nonneg hB (SchwartzCoshCancellation.moment_nonneg _ _),
    fun r => weighted_norm_le N (j+1) c g r B (hK r)⟩

lemma zero_weighted (N : ℕ) {c : ℝ} (hc : 0≤c) (g : 𝓢(ℝ,ℂ))
    (hg : (∫v:ℝ,g v)=0) :
    ∃ C : ℝ, 0≤C ∧ ∀ r : ℝ, (1+|r|)^N*‖packet 0 c g r‖ ≤ C := by
  let A : ℝ := CoshCancellationBound.constant N c*SchwartzCoshCancellation.moment N g
  let B : ℝ := coefficient 0*(2^N*(N.factorial:ℝ)*Real.exp 1)
  have hA : 0≤A := mul_nonneg (CoshCancellationBound.constant_pos N hc).le
    (SchwartzCoshCancellation.moment_nonneg _ _)
  have hB : 0≤B := mul_nonneg (coefficient_nonneg _) (by positivity)
  refine ⟨A+B*SchwartzCoshCancellation.moment N g,
    add_nonneg hA (mul_nonneg hB (SchwartzCoshCancellation.moment_nonneg _ _)),fun r => ?_⟩
  by_cases hr : 0≤r
  · have H := weighted_norm_le N 0 c g r B (fun v => by
      rw [abs_of_nonneg hr]
      exact (positive_weighted N 0 c hr v).trans
        (le_mul_of_one_le_right hB (one_le_pow₀ (by linarith [abs_nonneg v]))))
    exact H.trans (le_add_of_nonneg_left hA)
  · have H := SchwartzCoshCancellation.small_x N hc g hg (Real.exp_pos r)
      (Real.exp_le_one_iff.mpr (le_of_not_ge hr))
    rw [Real.log_exp, ← packet_zero] at H
    have H' := (le_div_iff₀ (by positivity : 0<(1+|r|)^N)).mp H
    have hM : 0≤B*SchwartzCoshCancellation.moment N g := mul_nonneg hB
      (SchwartzCoshCancellation.moment_nonneg _ _)
    dsimp [A] at *
    nlinarith

/-- Every logarithmic polynomial moment is bounded for the actual kernel integrals. -/
theorem weighted (N j : ℕ) {c : ℝ} (hc : 0≤c) (g : 𝓢(ℝ,ℂ))
    (hg : (∫v:ℝ,g v)=0) :
    ∃ C : ℝ, 0≤C ∧ ∀ r : ℝ, (1+|r|)^N*‖packet j c g r‖ ≤ C := by
  cases j with
  | zero => exact zero_weighted N hc g hg
  | succ j => exact positive_index_weighted N j hc g

end DirichletWeylBound.LogCoshLaplace
