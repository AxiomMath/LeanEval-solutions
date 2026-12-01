module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactKLGaussianSpectral

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CompactJIntegralContinuity
open Complex MeasureTheory Set PositiveWeightedL2Core CompactKLSpectralProduct CompactKLGaussianSpectral
open scoped ComplexConjugate Topology

def value (f g : core) (x : ℝ) : ℂ := ∫t : ℝ,kernel f g x t

lemma continuousOn_value (f g : core) : ContinuousOn (value f g) (Ioi 0) := by
  have hc : ContinuousOn (fun x : ℝ => ∫t : ℝ in Ioi 0,halfKernel f g x t) (Ioi 0) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_of_dominated
      (bound := fun t : ℝ => (2*Real.sqrt 2)*(|t| *Real.cosh (Real.pi*t)*‖forward f t‖*‖forward g t‖))
    · apply Filter.Eventually.of_forall
      intro y
      exact ((measurable_half f g).comp (f := fun t : ℝ => (y,t)) (by fun_prop)).aestronglyMeasurable
    · filter_upwards [Ioi_mem_nhds hx] with y hy
      exact Filter.Eventually.of_forall (fun t => norm_half_le f g hy t)
    · exact ((integrable_product f g).const_mul (2*Real.sqrt 2)).integrableOn
    · apply Filter.Eventually.of_forall
      intro t
      have hp : ContinuousAt (BesselJ.J (I*(2*t:ℝ))) x :=
        (BesselJ.continuousOn_J (by simp) x hx).continuousAt (Ioi_mem_nhds hx)
      have hm : ContinuousAt (BesselJ.J (-(I*(2*t:ℝ)))) x :=
        (BesselJ.continuousOn_J (by simp) x hx).continuousAt (Ioi_mem_nhds hx)
      exact ((continuousAt_const.mul (hp.sub hm)).mul continuousAt_const).mul continuousAt_const
  apply hc.congr
  intro x hx
  exact full_eq_half f g hx

lemma integrable_gaussian (f g : core) {p : ℝ} (hp : 0<p) :
    IntegrableOn (fun x : ℝ => (Real.exp (-p*x^2):ℂ)*value f g x) (Ioi 0) := by
  apply (integrable_joint f g hp).integral_prod_left.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [integral_const_mul]
  exact congrArg ((Real.exp (-p*x^2):ℂ)*·) (full_eq_half f g hx).symm

end DirichletWeylBound.CompactJIntegralContinuity
