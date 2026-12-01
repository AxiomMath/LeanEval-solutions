module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalKLSpatialRealization
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalCompactKLSpectralProduct
public import LeanEval.DirichletWeyl.WeylBoundDraft.PositiveSeedApproximation

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalKLSpatialCutoffs
open Complex MeasureTheory Set Filter PositiveWeightedL2Core KLHilbertMeasures PositiveHeightCutoff
open scoped Topology

/-- Each approximant is the literal spatial core of the original compact positive-height seed. -/
def core (φ : ℝ→ℂ) (hφ : ContinuousOn φ (Ioi 0)) (n : ℕ) : PositiveWeightedL2Core.core :=
  OriginalCompactKLSpectralProduct.spatialCore (PositiveSeedApproximation.approximation n φ)
    (PositiveSeedApproximation.continuous n hφ) (one_div_pos.mpr (radius_pos n))
    (PositiveSeedApproximation.support n φ)

def vector (φ : ℝ→ℂ) (hφ : ContinuousOn φ (Ioi 0)) (n : ℕ) : Hspace := toLp spatial (core φ hφ n)

lemma vector_ae (φ : ℝ→ℂ) (hφ : ContinuousOn φ (Ioi 0)) (n : ℕ) :
    (vector φ hφ n : Positive→ℂ)=ᵐ[spatial]
      fun x => OriginalKLSpatialRealization.realize (PositiveSeedApproximation.approximation n φ) x :=
  toLp_ae spatial (core φ hφ n)

lemma norm_sub_sq (φ : ℝ→ℂ) (hφ : ContinuousOn φ (Ioi 0))
    (he : IntegrableOn (fun y : ℝ => ‖φ y‖^2/y^2) (Ioi 0)) (n : ℕ) :
    ‖vector φ hφ n-OriginalKLSpatialRealization.vector φ hφ he‖^2=
      ∫y : ℝ in Ioi 0,‖PositiveSeedApproximation.approximation n φ y-φ y‖^2/y^2 := by
  rw [KLCompactLinear.norm_sq_integral]
  calc
    _ = ∫x : Positive,‖OriginalKLSpatialRealization.realize
        (fun y => PositiveSeedApproximation.approximation n φ y-φ y) x‖^2 ∂spatial := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (vector φ hφ n) (OriginalKLSpatialRealization.vector φ hφ he),
        vector_ae φ hφ n,OriginalKLSpatialRealization.vector_ae φ hφ he] with x hs hn hx
      rw [hs,Pi.sub_apply,hn,hx]
      simp only [OriginalKLSpatialRealization.realize,sub_div]
    _ = _ := OriginalKLSpatialRealization.integral_norm_sq _

/-- Actual compact positive-height cutoffs converge strongly in the exact spatial Hilbert space. -/
theorem tendsto_vector (φ : ℝ→ℂ) (hφ : ContinuousOn φ (Ioi 0))
    (he : IntegrableOn (fun y : ℝ => ‖φ y‖^2/y^2) (Ioi 0)) :
    Tendsto (vector φ hφ) atTop (𝓝 (OriginalKLSpatialRealization.vector φ hφ he)) := by
  have ht := PositiveSeedApproximation.tendsto_energy hφ he
  simp_rw [←norm_sub_sq φ hφ he] at ht
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hs

lemma tendsto_forward (φ : ℝ→ℂ) (hφ : ContinuousOn φ (Ioi 0))
    (he : IntegrableOn (fun y : ℝ => ‖φ y‖^2/y^2) (Ioi 0)) :
    Tendsto (fun n => KLHilbertIsometry.forward (vector φ hφ n)) atTop
      (𝓝 (KLHilbertIsometry.forward (OriginalKLSpatialRealization.vector φ hφ he))) :=
  KLHilbertIsometry.forward.continuous.continuousAt.tendsto.comp (tendsto_vector φ hφ he)

lemma forward_ae (φ : ℝ→ℂ) (hφ : ContinuousOn φ (Ioi 0)) (n : ℕ) :
    (KLHilbertIsometry.forward (vector φ hφ n) : Positive→ℂ)=ᵐ[spectral]
      fun t => OriginalPoincareBessel.transform (I*(t:ℂ)) 1 (PositiveSeedApproximation.approximation n φ) := by
  have h := KLHilbertAdjoint.forward_ae (core φ hφ n)
  simp only [OriginalCompactKLSpectralProduct.transform_eq _ (PositiveSeedApproximation.continuous n hφ)
    (one_div_pos.mpr (radius_pos n)) (PositiveSeedApproximation.support n φ)]
  exact h

end DirichletWeylBound.OriginalKLSpatialCutoffs
