module
public import LeanEval.DirichletWeyl.WeylBoundDraft.GammaApproximateIdentity

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.GammaApproximateIdentityVarying
open Complex MeasureTheory Set Filter Metric GammaProbabilityKernel
open scoped Topology

/-- Actual mass one controls a uniformly small perturbation of any test function. -/
lemma perturbation_bound {e M : ℝ} (he : 0<e) {f g : ℝ → ℂ}
    (hbound : ∀v,‖f v-g v‖≤M) :
    ‖∫v:ℝ,(kappa e v:ℂ)*(f v-g v)‖≤M := by
  calc
    _ ≤ ∫v:ℝ,kappa e v*M := by
      apply norm_integral_le_of_norm_le ((integrable he).mul_const M)
      exact Eventually.of_forall (fun v => by
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (nonneg he v)]
        exact mul_le_mul_of_nonneg_left (hbound v) (nonneg he v))
    _ = M := by rw [integral_mul_const,GammaProbabilityMass.integral he,one_mul]

/-- The genuine Gamma approximate identity remains valid for uniformly converging compact tests. -/
theorem tendsto_integral {f : ℝ → ℝ → ℂ} {g : ℝ → ℂ}
    (hf : ∀e:ℝ,0<e→Continuous (f e) ∧ HasCompactSupport (f e))
    (hg : Continuous g) (hgc : HasCompactSupport g)
    (hfg : TendstoUniformly f g (𝓝[>] (0:ℝ))) :
    Tendsto (fun e => ∫v:ℝ,(kappa e v:ℂ)*f e v) (𝓝[>] (0:ℝ)) (𝓝 (g 0)) := by
  have hd : Tendsto (fun e => ∫v:ℝ,(kappa e v:ℂ)*(f e v-g v)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro a ha
    filter_upwards [GammaProbabilityConcentration.eventually_parameter,
      tendstoUniformly_iff.mp hfg (a/2) (by positivity)] with e he hefg
    rw [dist_zero_right]
    apply lt_of_le_of_lt (perturbation_bound he.1 (M := a/2) ?_) (half_lt_self ha)
    intro v
    simpa only [dist_eq_norm,norm_sub_rev] using (hefg v).le
  have h := hd.add (GammaApproximateIdentity.tendsto_integral_compact hg hgc)
  simp only [zero_add] at h
  apply h.congr'
  filter_upwards [GammaProbabilityConcentration.eventually_parameter] with e he
  have hfi := GammaApproximateIdentity.integrable_compact he.1 (hf e he.1).1 (hf e he.1).2
  have hgi := GammaApproximateIdentity.integrable_compact he.1 hg hgc
  simp_rw [mul_sub]
  rw [integral_sub hfi hgi,sub_add_cancel]

/-- Uniformly varying compact tests under the exact KL half-difference change of variables. -/
theorem tendsto_integral_half_difference {f : ℝ → ℝ → ℂ} {g : ℝ → ℂ}
    (hf : ∀e:ℝ,0<e→Continuous (f e) ∧ HasCompactSupport (f e))
    (hg : Continuous g) (hgc : HasCompactSupport g)
    (hfg : TendstoUniformly f g (𝓝[>] (0:ℝ))) (t : ℝ) :
    Tendsto (fun e => ∫r:ℝ,(kappa e ((t-r)/2):ℂ)*f e r)
      (𝓝[>] (0:ℝ)) (𝓝 ((2:ℂ)*g t)) := by
  let φ : ℝ ≃ₜ ℝ := (Homeomorph.mulLeft₀ (-2:ℝ) (by norm_num)).trans (Homeomorph.addLeft t)
  have hφ (v:ℝ) : φ v=t-2*v := by change t+(-2)*v=t-2*v; ring
  have hcomp : TendstoUniformly (fun e => f e ∘ φ) (g ∘ φ) (𝓝[>] (0:ℝ)) := by
    intro u hu
    filter_upwards [hfg u hu] with e he v
    exact he (φ v)
  have h := (tendsto_integral (f := fun e => f e ∘ φ) (g := g ∘ φ)
    (fun e he => ⟨(hf e he).1.comp φ.continuous,(hf e he).2.comp_homeomorph φ⟩)
    (hg.comp φ.continuous) (hgc.comp_homeomorph φ) hcomp).const_mul (2:ℂ)
  simp only [Function.comp_apply,hφ,mul_zero,sub_zero] at h
  simpa only [GammaApproximateIdentity.integral_half_difference] using h

end DirichletWeylBound.GammaApproximateIdentityVarying
