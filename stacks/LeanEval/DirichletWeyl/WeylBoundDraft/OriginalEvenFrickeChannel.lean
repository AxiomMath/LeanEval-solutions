module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalPoincareReflection
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalReflectionFricke
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalEvenHilbert
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalFrickeChannel

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalEvenFrickeChannel
open Complex CompactQuotientL2 OriginalReflectionParity
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2 ≠ 1)

omit [NeZero q] in
lemma normalized_even (f : PositiveComplexL2Tests.space) :
    OriginalReflection.operator χ (PositivePoincareLinear.normalized χ f) =
      PositivePoincareLinear.normalized χ f := by
  change OriginalReflection.operator χ (PositivePoincareLinear.value χ (PositiveComplexL2Tests.heightMul f)) =
    PositivePoincareLinear.value χ (PositiveComplexL2Tests.heightMul f)
  unfold PositivePoincareLinear.value
  simpa only [neg_zero] using OriginalPoincareReflection.operator_value χ 0 _ _ _ _

lemma embedding_even (g : PositiveComplexL2Tests.H) :
    OriginalReflection.operator χ (NonquadraticEisensteinEmbedding.embedding χ hχ g) =
      NonquadraticEisensteinEmbedding.embedding χ hχ g := by
  have h := NonquadraticEisensteinEmbedding.embedding_unique χ hχ
    ((OriginalReflection.isometry χ).comp (NonquadraticEisensteinEmbedding.embedding χ hχ)) (fun f => by
      change OriginalReflection.operator χ (NonquadraticEisensteinEmbedding.embedding χ hχ
        (PositiveComplexL2Tests.toLp f)) = _
      rw [NonquadraticEisensteinEmbedding.embedding_toLp, normalized_even])
  exact DFunLike.congr_fun h g

lemma logarithmic_even (g : LogarithmicL2Unitary.K) :
    OriginalReflection.operator χ (NonquadraticLogarithmicChannel.channel χ hχ g) =
      NonquadraticLogarithmicChannel.channel χ hχ g :=
  embedding_even χ hχ _

/-- The actual selected Fricke synthesis lies in the even original Hilbert subspace. -/
lemma channel_even (g : LogarithmicL2Unitary.K) :
    OriginalReflection.operator χ (OriginalFrickeChannel.channel χ hχ g) =
      OriginalFrickeChannel.channel χ hχ g := by
  change OriginalReflection.operator χ (OriginalFricke.operator (χ⁻¹)
    (NonquadraticLogarithmicChannel.channel (χ⁻¹) (OriginalFrickeChannel.inverse_nonquadratic χ hχ) g)) = _
  have h := OriginalReflectionFricke.operator_commute (χ⁻¹)
    (NonquadraticLogarithmicChannel.channel (χ⁻¹) (OriginalFrickeChannel.inverse_nonquadratic χ hχ) g)
  simp only [inv_inv] at h
  rw [h, logarithmic_even]
  rfl

lemma restriction_evenPart (F : DomainL2 q) :
    OriginalFrickeChannel.restriction χ hχ (evenPart χ F) =
      OriginalFrickeChannel.restriction χ hχ F := by
  apply ext_inner_right ℂ
  intro g
  change inner ℂ (IsometricChannelProjection.restriction (OriginalFrickeChannel.channel χ hχ) (evenPart χ F)) g =
    inner ℂ (IsometricChannelProjection.restriction (OriginalFrickeChannel.channel χ hχ) F) g
  rw [IsometricChannelProjection.inner_restriction, IsometricChannelProjection.inner_restriction,
    OriginalEvenHilbert.inner_even_left, OriginalEvenHilbert.evenPart_eq χ _ (channel_even χ hχ g)]

lemma projection_evenPart (F : DomainL2 q) :
    OriginalFrickeChannel.projection χ hχ (evenPart χ F) = OriginalFrickeChannel.projection χ hχ F := by
  change OriginalFrickeChannel.channel χ hχ (OriginalFrickeChannel.restriction χ hχ (evenPart χ F)) =
    OriginalFrickeChannel.channel χ hχ (OriginalFrickeChannel.restriction χ hχ F)
  rw [restriction_evenPart]

/-- The actual selected continuous coefficient is unchanged, including its exact dt normalization. -/
lemma standard_evenPart (F : DomainL2 q) (t : ℝ) :
    OriginalFrickeChannel.standardTransform χ hχ (evenPart χ F) t =
      OriginalFrickeChannel.standardTransform χ hχ F t := by
  have h := restriction_evenPart χ hχ F
  simp only [OriginalFrickeChannel.restriction_apply] at h
  unfold OriginalFrickeChannel.standardTransform OriginalChannelStandardDensity.standardTransform
  change (ScalarFourierResolvent.transform (OriginalChannelProjection.restriction (χ⁻¹)
    (OriginalFrickeChannel.inverse_nonquadratic χ hχ) (OriginalFricke.operator χ (evenPart χ F)))) (t/(2*Real.pi)) =
    (ScalarFourierResolvent.transform (OriginalChannelProjection.restriction (χ⁻¹)
    (OriginalFrickeChannel.inverse_nonquadratic χ hχ) (OriginalFricke.operator χ F))) (t/(2*Real.pi))
  rw [h]

end DirichletWeylBound.OriginalEvenFrickeChannel
