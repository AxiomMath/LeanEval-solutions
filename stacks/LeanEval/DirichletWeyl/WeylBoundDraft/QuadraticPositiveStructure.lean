module

public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticCuspidalSynthesis
public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticPositiveFricke
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalPoincareReflection
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalReflectionFricke
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalEvenHilbert
public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeCuspidal

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticPositiveStructure
open Complex MeasureTheory Set CompactQuotientL2 CompactSmoothL2Tests OriginalReflectionParity
open QuadraticConstantVector
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2=1)
include hχ

/-- The genuine constant class is even under the actual quotient reflection. -/
lemma reflection_one : OriginalReflection.operator χ (oneVector q)=oneVector q := by
  have ht := (measurePreserving_smul UpperHalfPlane.J volume).quasiMeasurePreserving.ae_eq_comp
    (representative_one χ hχ)
  apply Lp.ext
  filter_upwards [OriginalReflection.value_ae χ (oneVector q),oneVector_ae q,
    ht.filter_mono (ae_mono Measure.restrict_le_self)] with z hv ho ht
  exact hv.trans (ht.trans ho.symm)

/-- Actual constant-subtracted incomplete synthesis is even on all L2 inputs, by genuine test density. -/
lemma synthesis_even (g : H) :
    OriginalReflection.operator χ (QuadraticBoundedSynthesis.synthesis χ g)=
      QuadraticBoundedSynthesis.synthesis χ g := by
  refine denseRange_toLp.induction ?_ ?_ g
  · rintro _ ⟨f,rfl⟩
    rw [QuadraticBoundedSynthesis.synthesis_test χ hχ,QuadraticConstantConsumer.value,
      QuadraticConstantProjection.subtracted,map_sub,map_smul,reflection_one χ hχ,
      OriginalPoincareReflection.operator_value]
    simp only [neg_zero]
  · exact isClosed_eq ((OriginalReflection.operator χ).continuous.comp
      (QuadraticBoundedSynthesis.synthesis χ).continuous) (QuadraticBoundedSynthesis.synthesis χ).continuous

lemma channel_even (g : QuadraticPositiveFricke.Positive) :
    OriginalReflection.operator χ (QuadraticPositiveFricke.channel χ hχ g)=
      QuadraticPositiveFricke.channel χ hχ g := by
  change OriginalReflection.operator χ (OriginalFricke.operator (χ⁻¹)
    (QuadraticBoundedSynthesis.synthesis (χ⁻¹)
      (ScalarFourierResolvent.transform.symm (g : PositiveFrequencyL2.H))))=OriginalFricke.operator (χ⁻¹)
      (QuadraticBoundedSynthesis.synthesis (χ⁻¹)
        (ScalarFourierResolvent.transform.symm (g : PositiveFrequencyL2.H)))
  have H := OriginalReflectionFricke.operator_commute (χ⁻¹)
    (QuadraticBoundedSynthesis.synthesis (χ⁻¹)
      (ScalarFourierResolvent.transform.symm (g : PositiveFrequencyL2.H)))
  simp only [inv_inv] at H
  rw [H,synthesis_even (χ⁻¹) (QuadraticPoincareConstant.inverse_quadratic χ hχ)]

lemma restriction_evenPart (F : DomainL2 q) :
    QuadraticPositiveFricke.restriction χ hχ (evenPart χ F)=QuadraticPositiveFricke.restriction χ hχ F := by
  apply ext_inner_right ℂ
  intro g
  change inner ℂ (IsometricChannelProjection.restriction (QuadraticPositiveFricke.channel χ hχ) (evenPart χ F)) g=
    inner ℂ (IsometricChannelProjection.restriction (QuadraticPositiveFricke.channel χ hχ) F) g
  rw [IsometricChannelProjection.inner_restriction,IsometricChannelProjection.inner_restriction,
    OriginalEvenHilbert.inner_even_left,OriginalEvenHilbert.evenPart_eq χ _ (channel_even χ hχ g)]

lemma projection_evenPart (F : DomainL2 q) :
    QuadraticPositiveFricke.projection χ hχ (evenPart χ F)=QuadraticPositiveFricke.projection χ hχ F := by
  change QuadraticPositiveFricke.channel χ hχ (QuadraticPositiveFricke.restriction χ hχ (evenPart χ F))=_
  rw [restriction_evenPart]
  rfl

lemma transform_cusp (F : DomainL2 q) (hF : F∈CuspidalZeroModeClosed.closedSubmodule χ) :
    QuadraticFrickeChannel.channelTransform χ F=0 := by
  change QuadraticChannelAdjoint.channelTransform (χ⁻¹) (OriginalFricke.operator χ F)=0
  exact QuadraticCuspidalSynthesis.transform_cusp (χ⁻¹)
    (QuadraticPoincareConstant.inverse_quadratic χ hχ) _ (FrickeCuspidal.preserves χ F hF)

lemma restriction_cusp (F : DomainL2 q) (hF : F∈CuspidalZeroModeClosed.closedSubmodule χ) :
    QuadraticPositiveFricke.restriction χ hχ F=0 := by
  rw [QuadraticPositiveFricke.restriction_eq,transform_cusp χ hχ F hF,map_zero]

lemma projection_cusp (F : DomainL2 q) (hF : F∈CuspidalZeroModeClosed.closedSubmodule χ) :
    QuadraticPositiveFricke.projection χ hχ F=0 := by
  change QuadraticPositiveFricke.channel χ hχ (QuadraticPositiveFricke.restriction χ hχ F)=0
  rw [restriction_cusp χ hχ F hF,map_zero]

end DirichletWeylBound.QuadraticPositiveStructure
