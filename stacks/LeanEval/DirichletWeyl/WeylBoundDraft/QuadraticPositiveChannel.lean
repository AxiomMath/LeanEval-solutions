module

public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticSynthesisGram
public import LeanEval.DirichletWeyl.WeylBoundDraft.PositiveFrequencyL2
public import LeanEval.DirichletWeyl.WeylBoundDraft.IsometricChannelProjection
public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticChannelAdjoint

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticPositiveChannel
open Complex MeasureTheory CompactQuotientL2
open scoped ComplexConjugate FourierTransform
abbrev H := PositiveFrequencyL2.H
abbrev Positive := PositiveFrequencyL2.space

lemma reflected_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2=1)
    (F G : Positive) : inner ℂ (QuadraticSpectralReflection.operator χ hχ (F:H)) (G:H) = 0 := by
  rw [QuadraticSpectralReflection.inner_operator]
  apply integral_eq_zero_of_ae
  filter_upwards [PositiveFrequencyL2.nonpositive_zero G,
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae
      (PositiveFrequencyL2.nonpositive_zero F)] with t hg hf
  by_cases ht : t≤0
  · simp [hg ht]
  · simp [hf (by linarith)]

/-- Genuine synthesis of positive-frequency quadratic spectral packets. -/
def linear {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : Positive →ₗ[ℂ] DomainL2 q :=
  (QuadraticBoundedSynthesis.synthesis χ).toLinearMap.comp
    (ScalarFourierResolvent.transform.symm.toLinearEquiv.toLinearMap.comp
      PositiveFrequencyL2.space.subtype)

lemma inner_linear {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2=1)
    (F G : Positive) : inner ℂ (linear χ F) (linear χ G) = inner ℂ F G := by
  change inner ℂ (QuadraticBoundedSynthesis.synthesis χ (ScalarFourierResolvent.transform.symm (F:H)))
    (QuadraticBoundedSynthesis.synthesis χ (ScalarFourierResolvent.transform.symm (G:H))) = _
  rw [QuadraticSynthesisGram.gram χ hχ]
  change inner ℂ (ScalarFourierResolvent.transform.symm (F:H))
    (ScalarFourierResolvent.transform.symm (G:H)) +
    inner ℂ (QuadraticSpectralReflection.operator χ hχ
      (ScalarFourierResolvent.transform (ScalarFourierResolvent.transform.symm (F:H))))
      (ScalarFourierResolvent.transform (ScalarFourierResolvent.transform.symm (G:H))) = _
  rw [ScalarFourierResolvent.transform.apply_symm_apply,ScalarFourierResolvent.transform.apply_symm_apply,
    reflected_zero χ hχ,add_zero,ScalarFourierResolvent.transform.symm.inner_map_map]
  rfl

/-- Isometry proved from the true reflected Gram and opposite halfline supports. -/
def channel {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2=1) :
    Positive →ₗᵢ[ℂ] DomainL2 q :=
  LinearMap.isometryOfInner (linear χ) (inner_linear χ hχ)

lemma restriction_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2=1)
    (F : DomainL2 q) : IsometricChannelProjection.restriction (channel χ hχ) F =
      PositiveFrequencyL2.truncate (QuadraticChannelAdjoint.channelTransform χ F) := by
  apply ext_inner_right ℂ
  intro g
  rw [IsometricChannelProjection.inner_restriction,PositiveFrequencyL2.inner_truncate]
  change inner ℂ F (QuadraticBoundedSynthesis.synthesis χ (ScalarFourierResolvent.transform.symm (g:H))) =
    inner ℂ (ScalarFourierResolvent.transform (QuadraticChannelAdjoint.restriction χ F)) (g:H)
  rw [←QuadraticChannelAdjoint.inner_restriction]
  exact (ScalarFourierResolvent.transform.inner_map_map
    (QuadraticChannelAdjoint.restriction χ F) (ScalarFourierResolvent.transform.symm (g:H))).symm.trans
      (by rw [ScalarFourierResolvent.transform.apply_symm_apply])

/-- Original orthogonal channel projection; its isometry is now a theorem. -/
def projection {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2=1) :
    DomainL2 q →L[ℂ] DomainL2 q := IsometricChannelProjection.projection (channel χ hχ)

lemma idempotent {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2=1) (F : DomainL2 q) :
    projection χ hχ (projection χ hχ F) = projection χ hχ F :=
  IsometricChannelProjection.idempotent _ F

lemma selfadjoint {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2=1) :
    (projection χ hχ).adjoint = projection χ hχ := IsometricChannelProjection.selfadjoint _

lemma norm_projection_sq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2=1)
    (F : DomainL2 q) : ‖projection χ hχ F‖^2 =
      ∫ t in Set.Ioi (0:ℝ), ‖QuadraticChannelAdjoint.channelTransform χ F t‖^2 := by
  rw [projection,IsometricChannelProjection.norm_projection,restriction_eq,
    PositiveFrequencyL2.norm_truncate_sq]

end DirichletWeylBound.QuadraticPositiveChannel
