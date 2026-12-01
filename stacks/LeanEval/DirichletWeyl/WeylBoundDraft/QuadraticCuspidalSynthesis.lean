module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ExponentialTestMoment
public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticChannelAdjoint
public import LeanEval.DirichletWeyl.WeylBoundDraft.NonquadraticEisensteinRange

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticCuspidalSynthesis
open Complex MeasureTheory Set CompactQuotientL2 CompactSmoothL2Tests
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2=1)

include hχ
omit hχ in
lemma inner_poincare (F : DomainL2 q) (hF : F∈CuspidalZeroModeClosed.closedSubmodule χ) (g : space) :
    inner ℂ F (PoincareDomainL2.value χ 0 (QuadraticLogMoment.profile g.val)
      (QuadraticLogMoment.continuous_profile g.val (smooth g).continuous (support_bounds g))
      (Real.exp_pos (lower g)) (QuadraticLogMoment.support_profile g.val (support_bounds g)))=0 := by
  exact NonquadraticEisensteinRange.inner_normalized_eq_zero χ F hF
    (LogarithmicInverseTests.ofLog g.val (smooth g).continuous (support_bounds g))

/-- True compact unfolding isolates the original constant pairing in the bounded synthesis. -/
lemma inner_test (F : DomainL2 q) (hF : F∈CuspidalZeroModeClosed.closedSubmodule χ) (g : space) :
    inner ℂ F (QuadraticBoundedSynthesis.synthesis χ (toLp g))=
      -((inner ℂ F (QuadraticConstantVector.oneVector q)/(QuadraticConstantVector.covolume q:ℂ))*
        ExponentialTestMoment.moment g) := by
  rw [QuadraticBoundedSynthesis.synthesis_test χ hχ,QuadraticConstantConsumer.value,
    QuadraticConstantProjection.subtracted,inner_sub_right,inner_smul_right,
    inner_poincare χ F hF,zero_sub,QuadraticLogMoment.moment_profile]
  unfold ExponentialTestMoment.moment
  ring

/-- The actual cusp vector is orthogonal to constants; exponential test growth forces this pairing to vanish. -/
lemma inner_constant (F : DomainL2 q) (hF : F∈CuspidalZeroModeClosed.closedSubmodule χ) :
    inner ℂ F (QuadraticConstantVector.oneVector q)=0 := by
  have hz := ExponentialTestMoment.zero_of_bound
    (inner ℂ F (QuadraticConstantVector.oneVector q)/(QuadraticConstantVector.covolume q:ℂ))
    (‖F‖*Real.sqrt 2) (fun g => by
      calc
        _ = ‖inner ℂ F (QuadraticBoundedSynthesis.synthesis χ (toLp g))‖ := by
          rw [inner_test χ hχ F hF,norm_neg]
        _ ≤ ‖F‖*‖QuadraticBoundedSynthesis.synthesis χ (toLp g)‖ := norm_inner_le_norm _ _
        _ ≤ ‖F‖*(Real.sqrt 2*‖toLp g‖) := mul_le_mul_of_nonneg_left
          (QuadraticBoundedSynthesis.norm_synthesis_apply_le χ hχ _) (norm_nonneg F)
        _ = _ := by ring)
  have hcov : (QuadraticConstantVector.covolume q:ℂ)≠0 :=
    Complex.ofReal_ne_zero.mpr (QuadraticConstantVector.covolume_pos q).ne'
  have H := congrArg (fun z:ℂ => z*(QuadraticConstantVector.covolume q:ℂ)) hz
  simpa only [div_mul_cancel₀ _ hcov,zero_mul] using H

lemma constant_inner (F : DomainL2 q) (hF : F∈CuspidalZeroModeClosed.closedSubmodule χ) :
    inner ℂ (QuadraticConstantVector.oneVector q) F=0 := by
  rw [←inner_conj_symm,inner_constant χ hχ F hF,map_zero]

/-- The genuine quadratic bounded synthesis lies in the true cusp orthogonal complement. -/
lemma inner_synthesis (F : DomainL2 q) (hF : F∈CuspidalZeroModeClosed.closedSubmodule χ) (g : H) :
    inner ℂ F (QuadraticBoundedSynthesis.synthesis χ g)=0 := by
  refine denseRange_toLp.induction ?_ ?_ g
  · rintro _ ⟨f,rfl⟩
    rw [inner_test χ hχ F hF,inner_constant χ hχ F hF,zero_div,zero_mul,neg_zero]
  · exact isClosed_eq (continuous_const.inner (QuadraticBoundedSynthesis.synthesis χ).continuous) continuous_const

lemma restriction_cusp (F : DomainL2 q) (hF : F∈CuspidalZeroModeClosed.closedSubmodule χ) :
    QuadraticChannelAdjoint.restriction χ F=0 := by
  apply ext_inner_right ℂ
  intro g
  rw [QuadraticChannelAdjoint.inner_restriction,inner_synthesis χ hχ F hF,inner_zero_left]

lemma transform_cusp (F : DomainL2 q) (hF : F∈CuspidalZeroModeClosed.closedSubmodule χ) :
    QuadraticChannelAdjoint.channelTransform χ F=0 := by
  change ScalarFourierResolvent.transform (QuadraticChannelAdjoint.restriction χ F)=0
  rw [restriction_cusp χ hχ F hF,map_zero]

end DirichletWeylBound.QuadraticCuspidalSynthesis
